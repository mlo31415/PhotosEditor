"""
PhotosEditor.py
A GUI application for browsing and editing photos from a Piwigo album.

Left panel  – Scrollable thumbnail grid of photos in the selected album.
Right panel – Photo Editor: full-size display + Custom Fields (no EXIF section),
              modeled closely on the Photo Viewer in PhotosUploader.

Requires: pip install Pillow requests
Shares AlbumHierarchy.py in ../PiwigoHelpers with ../PhotosUploader.
"""

import os
import re
import sys
import glob
import json
import shutil
import subprocess
import tempfile
import threading
import logging
import warnings
import time
import hashlib
import xml.etree.ElementTree as ET
import tkinter as tk
from tkinter import ttk, messagebox, filedialog, font as tkfont
from pathlib import Path
from io import BytesIO
from datetime import datetime
from typing import NamedTuple

try:
    from PIL import Image, ImageTk, ImageDraw, IptcImagePlugin
    PIL_AVAILABLE = True
except Exception:
    PIL_AVAILABLE = False

try:
    import requests
    import urllib3
    REQUESTS_AVAILABLE = True
except Exception:
    REQUESTS_AVAILABLE = False

# ---------------------------------------------------------------------------
# Locate and import the shared AlbumHierarchy module
# ---------------------------------------------------------------------------
# When frozen by PyInstaller, __file__ is inside the read-only _MEIPASS temp
# dir.  Use sys.executable (the .exe path) to get the writable install dir.
if getattr(sys, "frozen", False):
    _SCRIPT_DIR = Path(sys.executable).resolve().parent
else:
    _SCRIPT_DIR = Path(__file__).resolve().parent

_PIWIGO_HELPERS = _SCRIPT_DIR.parent / "PiwigoHelpers"
# How a face is shown is shared with SlideShow, so the same face is cropped and
# ringed identically in both: FaceGeometry lives in HelpersPackage, either linked
# into this directory or found as a sibling of it.
_HELPERS_PACKAGE = _SCRIPT_DIR.parent / "HelpersPackage"

for _dir in (_PIWIGO_HELPERS, _HELPERS_PACKAGE):
    if _dir.is_dir() and str(_dir) not in sys.path:
        sys.path.insert(0, str(_dir))

try:
    import AlbumHierarchy
    from AlbumTreeWidget import AlbumTreeWidget
    import TagHandler
    import DateUtils
    import PhotoRestoration
    from FaceGeometry import (FaceCircleOnDisplay, RoundFaceThumbnail,
                              FaceSize, SmallFaceCutoff)
    # Override the params-file path to the exe/script's own directory.
    AlbumHierarchy.PARAMS_FILE = _SCRIPT_DIR / "PhotosEditor Params.json"
except ImportError as _e:
    import tkinter as _tk
    import tkinter.messagebox as _mb
    _tk.Tk().withdraw()
    _frozen = getattr(sys, "frozen", False)
    _hint = ("This is a packaging error — please report it to the developer."
             if _frozen else
             f"Expected to find them in:\n{_PIWIGO_HELPERS}\nand\n{_HELPERS_PACKAGE}\n\n"
             "Ensure the PiwigoHelpers and HelpersPackage folders are siblings of the PhotosEditor folder.")
    _mb.showerror("Startup Error",
                  f"Cannot import a module PhotosEditor needs.\n\n{_hint}\n\nDetail: {_e}")
    sys.exit(1)

from CredentialStore import CredentialStore, CredentialError
_store = CredentialStore(_SCRIPT_DIR, "PhotosEditor Params.json")

# ---------------------------------------------------------------------------
# Logging
# ---------------------------------------------------------------------------
logging.basicConfig(
    level=logging.WARNING,
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
    datefmt="%H:%M:%S",
)
logging.getLogger("urllib3").setLevel(logging.WARNING)
logger = logging.getLogger("PhotosEditor")

# ---------------------------------------------------------------------------
# Constants (mirrored from PhotosUploader)
# ---------------------------------------------------------------------------
CUSTOM_FIELDS = [
    ('photo_source',    'Photographer/Source'),
    ('date_of_photo',   'Date of Photo'),
    ('comments',        'Caption'),
    ('tags',            'Tags'),
]

# The editor loads the ORIGINAL, since saving an edit sends the editor's image
# back in place of it; a derivative would silently downsize the photo.  These
# sizes are only the fallback for a photo with no element_url, largest first.
VIEWER_FALLBACK_SIZES = ("xxlarge", "xlarge", "large", "medium", "small",
                         "2small", "thumb")
STATE_FILE         = _SCRIPT_DIR / "PhotosEditor state.json"

# Uploading is off unless the params file says otherwise, so a fresh setup, a
# lost params file or an unreadable one all leave Piwigo untouched.  Every
# operation that writes to the server asks first while it is off; the choice to
# turn it on is written back under this key.
UPLOADS_ENABLED_KEY = "uploads_enabled"

# Where Review SS Comments looks for SlideShow's output logs.  Up here with the
# other settings rather than beside the rest of the SlideShow support, because
# _OP_PARAMS below needs both of these.
SS_REVIEW_DIR_KEY = "ss_review_dir"
SS_LOG_GLOB       = "SlideShow Output *.json"

# The three things PhotosEditor is for, in the order they appear as tabs.  The
# labels are the modes: they are what the tab strip shows, what the state file
# remembers, and what _show_mode is asked for.
MODE_REVIEW = "Review Comments"
MODE_EDIT   = "Edit Photos"
MODE_MOVE   = "Move and Copy Photos"
_MODES      = (MODE_EDIT, MODE_MOVE, MODE_REVIEW)
MODE_KEY    = "mode"        # in the state file.  NOT "zoomed", which is the
                            # window's maximised-ness and always has been.


def _uploads_enabled() -> bool:
    """Whether uploading to Piwigo is turned on in the params file."""
    return bool(_store.load_op_params().get(UPLOADS_ENABLED_KEY, False))


class _Setting(NamedTuple):
    """One setting in the params file, as the Settings window needs to know it.

    restart_needed says whether changing it can take effect in the running
    program.  Every setting here is read from the file at the moment it is
    used -- inside a worker, or as an operation begins -- so none of them
    currently need one.  The flag exists for a setting that is ever read once
    at start-up and held: mark that one True and the window will offer the
    restart rather than leaving the change looking applied when it is not.
    """
    key:            str
    label:          str
    default:        object
    kind:           str      # "bool", "int", "float" or "folder"
    description:    str
    restart_needed: bool = False
    # A setting whose stored number is awkward to read can be shown in units of
    # `scale`, named by `unit`.  The file always keeps the plain number.
    scale:          float = 1
    unit:           str = ""
    # A folder setting wanted for the files in it is browsed for by picking one
    # of them: the folder chooser shows no files, so it cannot be used to tell
    # the right folder from a wrong one.  browse_glob is what to show.
    browse_glob:    str = ""


# Every setting PhotosEditor reads out of the params file.  The Settings window
# is built from this, so a setting added to the program and not to this list is
# one the user cannot see or change.
_OP_PARAMS = [
    _Setting(UPLOADS_ENABLED_KEY, "Uploading enabled", False, "bool",
             "Whether anything may be written to Piwigo at all.  Off unless the "
             "file says otherwise, so a lost or unreadable file leaves the "
             "server alone."),
    _Setting("max_upload_pixels", "Maximum upload size", None, "int",
             "Photos with more pixels than this (width × height) are asked "
             "about before uploading, rather than being sent or shrunk "
             "silently.  Blank means no limit.  4000 is four megapixels.",
             scale=1000, unit="thousand pixels"),
    _Setting("sync_metadata", "Sync metadata after upload", True, "bool",
             "Ask Piwigo to re-read the uploaded file's own metadata."),
    _Setting("refresh_representative", "Refresh album thumbnail", True, "bool",
             "Ask Piwigo to re-pick the album's cover photo after an upload."),
    _Setting("rate_limit_calls_per_second", "Server calls per second", 2.0,
             "float",
             "How fast to talk to Piwigo.  Lower is gentler on the server."),
    _Setting(SS_REVIEW_DIR_KEY, "SlideShow Files Folder", None, "folder",
             "What the Review tab reads.  Folder… takes every "
             f'"{SS_LOG_GLOB}" file in one folder -- that folder only, not the '
             "folders within it -- and any SlideShow adds later.  Files… takes "
             "the files chosen and no others.",
             browse_glob=SS_LOG_GLOB),
]


def _is_missing_photo(error: Exception) -> bool:
    """Whether Piwigo's answer means the photo is gone rather than that the
    fetch went wrong.  Piwigo says "image_id not found" with a 404; a network
    that is merely down says neither, and must not be reported as a deletion."""
    text = str(error).lower()
    return "image_id not found" in text or "404" in text


def _count_matching(folder: str, glob: str) -> int:
    """How many files in folder match glob.  -1 if there is no such folder."""
    try:
        path = Path(folder)
        return len(list(path.glob(glob))) if path.is_dir() else -1
    except Exception:
        return -1


def _ss_choice_summary(text: str, glob: str) -> tuple:
    """What the Settings box amounts to and the colour to say it in.

    The box holds either a folder -- every log in it, however many that turns
    out to be -- or particular logs separated by ";".  Which of the two it is,
    and whether it is any good, is the thing that cannot be seen by looking at
    a path, so it is spelled out under the box.
    """
    parts = [p.strip() for p in (text or "").split(";") if p.strip()]
    if not parts:
        return "", "gray"
    if len(parts) == 1 and Path(parts[0]).is_dir():
        n = _count_matching(parts[0], glob)
        if n < 1:
            return f"no {glob} files in it", "#a04000"
        return f"every {glob} file in it — {n} of them now", "gray"
    here     = [p for p in parts if Path(p).is_file()]
    missing  = len(parts) - len(here)
    not_logs = [p for p in here if not Path(p).match(glob)]
    if not here:
        return ("there is nothing at that path" if len(parts) == 1
                else "none of those files are there"), "#a04000"
    said = ("that one file only" if len(here) == 1
            else f"those {len(here)} files only")
    if missing:
        return f"{said} — {missing} of them no longer there", "#a04000"
    if not_logs:
        return (f"{said} — {len(not_logs)} of them not a {glob} file",
                "#a04000")
    return said, "gray"


def _pick_folder_by_its_files(parent, title: str, glob: str,
                              initialdir: str = "") -> str:
    """Choose a folder by picking one of the files in it.

    The folder chooser shows only folders, so it cannot be used to tell the
    right folder from an empty one -- which is the whole question when what is
    wanted is the folder holding a particular kind of file.  A file chooser
    filtered to that kind shows them, and its answer's parent is the folder.
    """
    chosen = filedialog.askopenfilename(
        parent=parent, title=title,
        initialdir=initialdir if initialdir and Path(initialdir).is_dir() else None,
        filetypes=[(f"SlideShow output files ({glob})", glob),
                   ("All files", "*.*")])
    return str(Path(chosen).resolve().parent) if chosen else ""


def _ss_review_source():
    """What Review SS Comments reads, from the params file.

    Either a folder, meaning every SlideShow log in it, or a list of paths,
    meaning those particular logs and no others.  A relative folder is resolved
    against the program's own directory rather than whatever directory it was
    started from -- which is where the value written before this became a
    setting came from, and what made it depend on how the program was launched.
    """
    value = _store.load_op_params().get(SS_REVIEW_DIR_KEY, "")
    if isinstance(value, list):
        return [str(v) for v in value]
    folder = str(value or "")
    if folder and not Path(folder).is_absolute():
        return str((_SCRIPT_DIR / folder).resolve())
    return folder


def _ss_logs_in(source) -> list:
    """The SlideShow logs a review source names, oldest first.

    A folder means every log in it -- including any SlideShow writes while the
    review is open, which is why a folder is kept as a folder rather than
    turned into a list of its files once.  A list means those logs alone.
    Either way only files that are actually there come back.
    """
    if isinstance(source, (str, Path)):
        folder = Path(source)
        return sorted(folder.glob(SS_LOG_GLOB)) if str(source) and folder.is_dir() else []
    return [p for p in (Path(f) for f in source or []) if p.is_file()]


def _ss_source_label(source) -> str:
    """A review source in words, for a message about it."""
    if isinstance(source, (str, Path)):
        return str(source)
    files = [Path(f) for f in source or []]
    if len(files) == 1:
        return str(files[0])
    return f"the {len(files)} chosen files"


def _migrate_ss_review_dir(state: dict) -> None:
    """Move the SlideShow folder out of the state file, where it used to be
    remembered, and into the params file, where it is now a setting.

    Done once and quietly: the folder is the same folder, and the user picked
    it long ago.  It is made absolute on the way.
    """
    old = str(state.pop(SS_REVIEW_DIR_KEY, "") or "")
    if not old or _store.load_op_params().get(SS_REVIEW_DIR_KEY):
        return
    folder = Path(old)
    if not folder.is_absolute():
        folder = _SCRIPT_DIR / folder
    if folder.is_dir():
        _store.set_op_param(SS_REVIEW_DIR_KEY, str(folder.resolve()))
        logger.info(f"Moved the SlideShow folder setting into "
                    f"{_store.params_file.name}: {folder}")


def _save_op_params(params: dict) -> bool:
    """Replace the params file with exactly these settings.  True if written.

    A whole-file write, not a key at a time: saving is also how a setting the
    program no longer reads leaves the file.
    """
    try:
        path = _store.params_file
        tmp = path.with_suffix(".tmp")
        tmp.write_text(json.dumps(params, indent=2), encoding="utf-8")
        tmp.replace(path)
        return True
    except Exception as e:
        logger.warning(f"Could not save the settings: {e}")
        return False


def _relaunch_command() -> list:
    """How to start another copy of this program: the frozen exe, or this
    script under the interpreter that is running it."""
    if getattr(sys, "frozen", False):
        return [sys.executable]
    return [sys.executable, str(Path(__file__).resolve())]


def _setting_display(setting: "_Setting", value) -> str:
    """A setting's value as the window shows it -- in the setting's own units,
    which are not always the file's."""
    if value is None or value == "":
        return "" if setting.kind != "bool" else "No"
    if setting.kind == "bool":
        return "Yes" if value else "No"
    if setting.kind == "folder":
        # A folder, or the particular files chosen instead of one
        if isinstance(value, list):
            return "; ".join(str(v) for v in value)
        return str(value)
    shown = value / setting.scale
    if setting.kind == "int" and float(shown).is_integer():
        return _format_setting(int(shown))
    return _format_setting(round(shown, 6))


def _parse_setting(setting: "_Setting", text: str):
    """What was typed, turned back into the number the file keeps, or a
    ValueError saying what is wrong with it.

    Returns None for an empty box, meaning "not set" -- which is only allowed
    where the setting has no default of its own to fall back to.
    """
    text = (text or "").strip()
    if not text:
        if setting.default is None:
            return None
        raise ValueError(f"{setting.label} cannot be blank")
    if setting.kind == "folder":
        # One folder means every log in it; anything else is the particular
        # logs to use, separated by ";" as the box shows them.  Stored as
        # absolute paths: a relative one would be read against whatever
        # directory the program happened to be started from.
        parts = [p.strip() for p in text.split(";") if p.strip()]
        if len(parts) == 1 and Path(parts[0]).expanduser().is_dir():
            return str(Path(parts[0]).expanduser().resolve())
        chosen = []
        for part in parts:
            path = Path(part).expanduser()
            if not path.exists():
                raise ValueError(f"{setting.label}: there is nothing at {part}")
            if path.is_dir():
                raise ValueError(f"{setting.label}: {part} is a folder, and only "
                                 f"one folder at a time can be used")
            chosen.append(str(path.resolve()))
        return chosen
    try:
        typed = float(text.replace(",", ""))
    except ValueError:
        want = "a whole number" if setting.kind == "int" else "a number"
        raise ValueError(f"{setting.label} must be {want}{_in_units(setting)}")
    if typed <= 0:
        raise ValueError(f"{setting.label} must be greater than zero")
    value = typed * setting.scale
    if setting.kind != "int":
        return value
    # In its own units a scaled setting may sensibly be typed with a fraction
    # -- 4000.5 thousand pixels is a whole number of pixels -- so what has to
    # come out whole is the number the file keeps, not the one typed.
    if not float(value).is_integer():
        raise ValueError(f"{setting.label} must be a whole number"
                         f"{_in_units(setting)}")
    return int(value)


def _in_units(setting: "_Setting") -> str:
    return f" of {setting.unit}" if setting.unit else ""

def _truncate(text: str, max_len: int) -> str:
    return text if len(text) <= max_len else text[: max_len - 1] + "\u2026"


def _is_sensible_date(date_str: str) -> bool:
    """True if date_str has a 4-digit year between 1927 and the current year inclusive.
    Handles both EXIF format (YYYY:MM:DD ...) and IPTC format (YYYYMMDD).
    """
    import datetime as _dt
    try:
        return 1926 < int(date_str[:4]) <= _dt.date.today().year
    except (ValueError, IndexError, TypeError):
        return False


def _sanitize_filename(name: str) -> str:
    """Make a string safe as a Windows file/folder name."""
    name = re.sub(r'[<>:"/\\|?*\x00-\x1f]', '_', name).strip().rstrip('. ')
    return name or "unnamed"


def _photo_filename(img_dict: dict) -> str:
    """Filename for a downloaded photo: Piwigo display name (sanitized),
    extension taken from the original file."""
    orig = img_dict.get("file") or ""
    ext = (Path(orig).suffix or
           Path((img_dict.get("element_url") or "").split("?")[0]).suffix or ".jpg")
    name = (img_dict.get("name") or "").strip() or Path(orig).stem or f"image_{img_dict.get('id')}"
    return _sanitize_filename(name) + ext.lower()


_NEEDS_ID_FORMS = {"needid", "needsid"}     # accepted spellings, punctuation-insensitive


def _is_needs_id_tag_name(name: str) -> bool:
    """True for the Needs-ID tag however it is spelled ("Needs-ID" as PE writes
    it, "needs id", "Need_ID", ...)."""
    return re.sub(r"[^a-z0-9]", "", (name or "").lower()) in _NEEDS_ID_FORMS


def _needs_identification(img: dict, needs_ids: set) -> bool:
    """True if the photo is one of those wanting identification: either it
    carries the Needs-ID tag (needs_ids holds the ids of those photos), or its
    caption -- Piwigo's comment -- has a "??" marking an unidentified person."""
    try:
        tagged = int(img.get("id", -1)) in needs_ids
    except (TypeError, ValueError):
        tagged = False
    return tagged or "??" in (img.get("comment") or "")


def _dict_to_xml(tag: str, value) -> "ET.Element":
    """Recursively convert a dict/list/scalar into an XML element tree."""
    # XML element names can't start with a digit or contain arbitrary punctuation
    tag = re.sub(r'[^A-Za-z0-9_.-]', '_', str(tag)) or "item"
    if tag[0].isdigit():
        tag = "_" + tag
    el = ET.Element(tag)
    if isinstance(value, dict):
        for k, v in value.items():
            el.append(_dict_to_xml(k, v))
    elif isinstance(value, (list, tuple)):
        for v in value:
            el.append(_dict_to_xml("item", v))
    elif value is not None:
        el.text = str(value)
    return el


_XML_TOP_FIELDS  = ("id", "file", "date_creation", "name", "author")   # comment goes in the .txt
_XML_ITEM_FIELDS = ("name", "id", "url", "page_url")   # kept for each tag/category item


def _write_photo_xml(path: Path, info: dict) -> None:
    """Write the selected subset of Piwigo info about a photo as an XML file."""
    data: dict = {k: info.get(k) for k in _XML_TOP_FIELDS}
    for lst_key in ("tags", "categories"):
        data[lst_key] = [{k: e.get(k) for k in _XML_ITEM_FIELDS if k in e}
                         for e in (info.get(lst_key) or [])]
    root_el = _dict_to_xml("photo", data)
    tree = ET.ElementTree(root_el)
    ET.indent(tree)
    tree.write(path, encoding="utf-8", xml_declaration=True)


def _format_duration(secs: float) -> str:
    secs = int(round(secs))
    if secs < 60:
        return f"{secs} second{'s' if secs != 1 else ''}"
    mins, s = divmod(secs, 60)
    if mins < 60:
        return f"{mins} minute{'s' if mins != 1 else ''}" + (f" {s} seconds" if s else "")
    hours, m = divmod(mins, 60)
    return f"{hours} hour{'s' if hours != 1 else ''}" + (f" {m} minutes" if m else "")


# ---------------------------------------------------------------------------
# SlideShow output-log support (Review SS Comments mode)
# ---------------------------------------------------------------------------
# A log whose every record is done is renamed with this prefix, which also
# takes it out of SS_LOG_GLOB and so out of the review scan
SS_COMPLETED_PREFIX = "Completed - "
# Record fields the SS user typed (shown bold red); the rest SS derived for itself
_SS_USER_TYPED_FIELDS = {"photo date"}      # "editor" heads the panel, "comment"
                                            # and the face names have their own widgets
_SS_USER_TEXT_FG = "#CC0000"                # emphasis colour for what the user typed

# One green marks the hovered face, in both halves of the screen.  On the photo
# it is a line over an arbitrary photograph, so it is used at full strength,
# with a dark ring beneath so it shows against a light picture.  On the row it
# is a background with red names on it, so the same green is lightened towards
# white until they are readable -- the same hue either way, not two greens.
_SS_FACE_RING     = "#00FF40"
_SS_FACE_RING_DARK = "#000000"


def _lighten(colour: str, toward_white: float) -> tuple:
    """A hex colour mixed with white, as an (r, g, b) triple."""
    r, g, b = (int(colour[i:i + 2], 16) for i in (1, 3, 5))
    return tuple(round(v + (255 - v) * toward_white) for v in (r, g, b))


_SS_ROW_HL_BG_RGB = _lighten(_SS_FACE_RING, 0.72)       # for cutting thumbnails
_SS_ROW_HL_BG     = "#%02X%02X%02X" % _SS_ROW_HL_BG_RGB


def _read_ss_records(path: Path) -> list[dict]:
    """Parse a SlideShow output log: concatenated pretty-printed JSON objects."""
    text = path.read_text(encoding="utf-8")
    decoder = json.JSONDecoder()
    records = []
    i = 0
    while i < len(text):
        if text[i].isspace():
            i += 1
            continue
        obj, i = decoder.raw_decode(text, i)
        records.append(obj)
    return records


def _ss_record_key(rec: dict) -> str:
    """Stable identity of one SS record, for the done-list: the photo, the save
    time, and a short digest of the record's own content.

    The digest separates records the photo and second alone would collide --
    two identifications of one photo saved within the same second, or records
    carrying no photo id at all.  Content is used rather than the log's file
    name because SlideShow renames its log on every save, so a name-based key
    would shift under the reviewer and re-offer records already dealt with.
    Keys beginning "_" are PE's own annotations (the log file name) and the
    "done" flag is the mark being recorded, so neither takes part: a record's
    key is the same before and after it is annotated or marked.
    """
    body = {k: v for k, v in rec.items()
            if not k.startswith("_") and k != "done"}
    digest = hashlib.sha1(
        json.dumps(body, sort_keys=True, ensure_ascii=False).encode("utf-8")
    ).hexdigest()[:8]
    return f'{rec.get("photo id")}|{rec.get("saved", "")}|{digest}'


def _ss_write_records(path: Path, records: list[dict]) -> None:
    """Rewrite a SlideShow log the way SlideShow writes it: pretty-printed JSON
    objects separated by a blank line, with each four-number face box compacted
    onto one line.  PE's own "_"-prefixed annotations are left out.  Written
    through a temporary file, so an interrupted write cannot destroy the log."""
    chunks = []
    for rec in records:
        body = {k: v for k, v in rec.items() if not k.startswith("_")}
        text = json.dumps(body, indent=2, ensure_ascii=False)
        text = re.sub(r"\[\s+(-?\d+),\s+(-?\d+),\s+(-?\d+),\s+(-?\d+)\s+\]",
                      r"[\1, \2, \3, \4]", text)
        chunks.append(text + "\n\n")
    tmp = path.with_suffix(".tmp")
    tmp.write_text("".join(chunks), encoding="utf-8")
    tmp.replace(path)


def _ss_rename_completed_log(path: Path) -> "Path | None":
    """Prefix a log whose every record is done, which also takes it out of
    SS_LOG_GLOB and so out of the review scan.  Returns the new path, or None
    if it was left alone."""
    if path.name.startswith(SS_COMPLETED_PREFIX):
        return None                             # already carries the prefix
    target = path.with_name(SS_COMPLETED_PREFIX + path.name)
    n = 2
    while target.exists():                      # never overwrite another log
        target = path.with_name(
            f"{SS_COMPLETED_PREFIX}{path.stem} ({n}){path.suffix}")
        n += 1
    try:
        path.rename(target)
        return target
    except OSError as e:
        logger.warning(f"Could not rename completed log {path.name}: {e}")
        return None


def _ss_mark_record_done_in_log(source, rec: dict) -> tuple:
    """Record that rec has been reviewed, in the log that holds it.

    source is the review's folder or its list of logs.  The log is re-read
    before it is rewritten, so anything SlideShow appended since it was loaded
    survives; and because SlideShow renames its log on every save, the rest of
    the source is searched when the expected name is gone.  A log left with
    every record done is renamed with SS_COMPLETED_PREFIX.

    Returns (found, completed_path): found is False if the record could not be
    located anywhere, completed_path the log's new name if this mark finished
    it off, else None.
    """
    key = _ss_record_key(rec)
    named = rec.get("_log file")
    logs = _ss_logs_in(source)
    # The log the record came out of first, then the others
    candidates = ([p for p in logs if p.name == named] +
                  [p for p in logs if p.name != named])
    for path in candidates:
        if not path.exists():
            continue
        try:
            recs = _read_ss_records(path)
        except Exception as e:
            logger.warning(f"Could not parse SS log {path.name}: {e}")
            continue
        for r in recs:
            if _ss_record_key(r) == key:
                r["done"] = True
                _ss_write_records(path, recs)
                completed = (_ss_rename_completed_log(path)
                             if all(x.get("done") for x in recs) else None)
                return True, completed
    return False, None


def _collect_ss_records(source) -> list[dict]:
    """Every record not yet marked done, from every SlideShow log the source
    names -- a folder, or particular logs -- ordered so that photos carrying
    more than one record come first, each photo's records adjacent, followed by
    the photos with a single record.  Groups and records keep the order they
    were met in (log files oldest first, since their names carry the date).
    Each record gains a "_log file" key naming its log."""
    records: list[dict] = []
    for path in _ss_logs_in(source):
        try:
            recs = _read_ss_records(path)
        except Exception as e:
            logger.warning(f"Could not parse SS log {path.name}: {e}")
            continue
        for rec in recs:
            if rec.get("done"):
                continue
            rec["_log file"] = path.name
            records.append(rec)

    by_photo: dict = {}
    for i, rec in enumerate(records):
        pid = rec.get("photo id")
        # A record with no photo id can't be grouped -- give it a key of its own
        by_photo.setdefault(pid if pid is not None else f"\0no id {i}", []).append(rec)
    groups = list(by_photo.values())
    return ([rec for g in groups if len(g) > 1 for rec in g] +
            [rec for g in groups if len(g) == 1 for rec in g])


def _ss_group_by_photo(records: list) -> list:
    """The records, gathered into one list per photo, keeping the order they
    arrived in.  _collect_ss_records already puts a photo's records together,
    so this only has to notice where one photo ends and the next begins."""
    groups: list = []
    index: dict = {}
    for i, rec in enumerate(records):
        pid = rec.get("photo id")
        key = pid if pid is not None else f"\0no id {i}"    # never grouped
        if key in index:
            groups[index[key]].append(rec)
        else:
            index[key] = len(groups)
            groups.append([rec])
    return groups


def _ss_face_key(face: dict):
    """What makes one detected face the same face across reports.  SlideShow's
    detection is deterministic, so the box matches exactly; the number is only
    a fallback for a record written without one."""
    box = face.get("box")
    if isinstance(box, (list, tuple)) and len(box) == 4:
        try:
            return ("box",) + tuple(int(v) for v in box)
        except (TypeError, ValueError):
            pass
    return ("number", face.get("number"))


def _ss_face_rows(group: list) -> list:
    """Every face detected in this photo, in the order SlideShow found them
    (left to right), as {key, number, box}.

    Built from all the reports together: if one report were written against a
    different detection than another, the faces only it saw still get a row
    rather than being dropped.
    """
    rows: list = []
    seen: dict = {}
    for rec in group:
        for i, face in enumerate(rec.get("faces") or []):
            key = _ss_face_key(face)
            if key in seen:
                continue
            seen[key] = True
            rows.append({"key":    key,
                         "number": face.get("number", i + 1),
                         "box":    face.get("box")})
    return rows


def _ss_named_face_keys(group: list) -> set:
    """The faces somebody has actually put a name to, over every report on this
    photo -- including reports with no column of their own, whether because
    they are collapsed duplicates or say nothing else at all."""
    named = set()
    for rec in group:
        for face in rec.get("faces") or []:
            if (face.get("name") or "").strip():
                named.add(_ss_face_key(face))
    return named


def _ss_hide_tiny_unnamed_rows(rows: list, group: list) -> list:
    """Leave out the rows for faces too small to identify.

    SlideShow now drops these before it ever writes a report, by the same rule
    from the shared FaceGeometry, but logs written before that still carry
    them: a photo of 296 can offer rows cut from a dozen stray pixels.

    A small face somebody has named anyway is kept.  They looked at it and knew
    who it was, so it is plainly not a stray, and hiding it would hide their
    work with it.
    """
    boxes = [r["box"] for r in rows if _ss_usable_box(r.get("box"))]
    cutoff = SmallFaceCutoff(boxes)
    if not cutoff:
        return rows
    named = _ss_named_face_keys(group)
    return [r for r in rows
            if not _ss_usable_box(r.get("box"))
            or FaceSize(r["box"]) >= cutoff
            or r["key"] in named]


def _ss_usable_box(box) -> bool:
    """A box that can be measured; a report written without one is left alone."""
    if not (isinstance(box, (list, tuple)) and len(box) == 4):
        return False
    try:
        return all(float(v) == float(v) for v in box)
    except (TypeError, ValueError):
        return False


def _ss_report_columns(group: list) -> list:
    """One column per review report worth showing.

    Reports saying nothing at all -- no names, no comment -- are left out, and
    reports saying exactly the same thing are collapsed into a single column
    carrying all of their records, so that duplicate submissions do not eat the
    width needed for genuinely differing opinions.
    """
    columns: list = []
    by_content: dict = {}
    for rec in group:
        names = {}
        for i, face in enumerate(rec.get("faces") or []):
            name = (face.get("name") or "").strip()
            if name:
                names[_ss_face_key(face)] = name
        comment = (rec.get("comment") or "").strip()
        if not names and not comment:
            continue                      # nothing to show, but still to be marked done
        editor = (rec.get("editor") or "").strip()
        content = (editor, comment, tuple(sorted(names.items())))
        if content in by_content:
            by_content[content]["records"].append(rec)
            continue
        col = {"records": [rec], "editor": editor, "comment": comment,
               "names": names, "saved": rec.get("saved", "")}
        by_content[content] = col
        columns.append(col)
    return columns


def _ss_column_heading(column: dict) -> str:
    """Who sent this report -- their email, or when it arrived if they left it
    blank -- with a count when identical reports were collapsed."""
    who = column.get("editor") or column.get("saved") or "(unknown)"
    n = len(column.get("records") or [])
    return f"{who}  ×{n}" if n > 1 else who


def _round_face_thumb(img: "Image.Image", box, bg: "str | tuple", size: int = 64) -> "ImageTk.PhotoImage":
    """A round thumbnail of the face at box (x, y, w, h), exactly as SlideShow
    cuts it for its Identify Photo table -- the cutting itself is the shared
    FaceGeometry, so the two cannot drift apart."""
    return ImageTk.PhotoImage(RoundFaceThumbnail(img, box, bg, size))


def _ss_face_circle_on_canvas(box, orig_size, display_rect):
    """Where to ring a SlideShow face on the editor canvas.

    box           (x, y, w, h) in original-photo pixels, as SS logged it
    orig_size     (width, height) of the original photo on Piwigo
    display_rect  (x0, y0, x1, y1) the photo occupies on the canvas

    Returns the (x0, y0, x1, y1) bounding box of the circle SS crops its
    thumbnail from, in canvas coordinates, or None when the box cannot belong
    to this photo (so a stale record never draws a ring in the wrong place).

    The arithmetic is the shared FaceGeometry's, so the ring drawn here and the
    thumbnail beside it are the same circle SlideShow used.
    """
    return FaceCircleOnDisplay(box, orig_size, display_rect)


def _load_state() -> dict:
    try:
        if STATE_FILE.exists():
            # Explicit encoding: album names carry accents, and the platform
            # default is not UTF-8 everywhere PE might run
            with open(STATE_FILE, encoding="utf-8") as f:
                return json.load(f)
    except Exception:
        pass
    return {}


def _save_state(state: dict) -> None:
    try:
        tmp = STATE_FILE.with_suffix(".tmp")
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(state, f, indent=2, ensure_ascii=False)
        tmp.replace(STATE_FILE)
    except Exception as e:
        logger.warning(f"Could not save state: {e}")


def _virtual_screen_bounds(win) -> tuple[int, int, int, int]:
    """(x, y, width, height) of the rectangle spanning all connected monitors. On Windows this is the true
    multi-monitor virtual desktop; elsewhere it falls back to Tk's primary-screen size."""
    if sys.platform.startswith("win"):
        try:
            import ctypes
            u = ctypes.windll.user32
            # SM_XVIRTUALSCREEN=76, SM_YVIRTUALSCREEN=77, SM_CXVIRTUALSCREEN=78, SM_CYVIRTUALSCREEN=79
            return (u.GetSystemMetrics(76), u.GetSystemMetrics(77),
                    u.GetSystemMetrics(78), u.GetSystemMetrics(79))
        except Exception:
            pass
    return (0, 0, win.winfo_screenwidth(), win.winfo_screenheight())


def _geometry_on_screen(win, geo: str) -> str:
    """Given a saved "WxH+X+Y", return a geometry guaranteed to land on a currently-connected monitor: if the
    window's title-bar corner is outside the virtual desktop (e.g. it was last used on a monitor that is no
    longer attached), clamp it back onto a real display. A genuine multi-monitor position is left untouched."""
    # Tk writes the offsets as +X+Y from the top-left, but -X-Y (from the right
    # and bottom edges) is equally valid and would otherwise slip past the check
    # unexamined, which is the one case this function exists to catch.
    m = re.match(r"(\d+)x(\d+)([+-])(-?\d+)([+-])(-?\d+)$", (geo or "").strip())
    if not m:
        return geo
    w, h = int(m.group(1)), int(m.group(2))
    vx, vy, vw, vh = _virtual_screen_bounds(win)
    x = int(m.group(4)) if m.group(3) == "+" else vx + vw - w - int(m.group(4))
    y = int(m.group(6)) if m.group(5) == "+" else vy + vh - h - int(m.group(6))
    margin = 60      # keep at least this much of the title bar grabbable inside the desktop
    if vx <= x <= vx + vw - margin and vy <= y <= vy + vh - margin:
        return geo   # top-left is on a visible monitor -> leave it alone
    nx = max(vx, min(x, vx + vw - w))
    ny = max(vy, min(y, vy + vh - h))
    return f"{w}x{h}+{nx}+{ny}"


class _Tooltip:
    """Hover tooltip that treats multiple widgets as one hover region.

    On Leave, uses the event's x_root/y_root (the position at the moment the
    mouse left) to check whether it moved to another widget in the group.
    This avoids async timing issues with after()-based coordinate polling.
    """

    def __init__(self, text_fn):
        self._text_fn  = text_fn
        self._tip      = None
        self._after_id = None
        self._widgets  = []
        self._root     = None

    def attach(self, widget):
        if not self._widgets:
            self._root = widget
        self._widgets.append(widget)
        widget.bind("<Enter>",       self._on_enter,          add="+")
        widget.bind("<Leave>",       self._on_leave,          add="+")
        widget.bind("<ButtonPress>", self._cancel_and_hide,   add="+")
        widget.bind("<Destroy>",     self._on_widget_destroy, add="+")

    def _coords_inside_group(self, wx: int, wy: int) -> bool:
        """Return True if screen point (wx, wy) falls inside any attached widget."""
        for w in self._widgets:
            try:
                x  = w.winfo_rootx()
                y  = w.winfo_rooty()
                if x <= wx < x + w.winfo_width() and y <= wy < y + w.winfo_height():
                    return True
            except Exception:
                pass
        return False

    def _on_enter(self, _event=None):
        # Already showing means the pointer came from a sibling in the group:
        # still the same region, so the tooltip already up is the one
        if self._after_id is None and self._tip is None:
            if self._root:
                self._after_id = self._root.after(500, self._show)

    def _coords_inside_tip(self, wx: int, wy: int) -> bool:
        """Return True if screen point (wx, wy) falls inside the tooltip window."""
        if self._tip is None:
            return False
        try:
            x  = self._tip.winfo_rootx()
            y  = self._tip.winfo_rooty()
            return x <= wx < x + self._tip.winfo_width() and y <= wy < y + self._tip.winfo_height()
        except Exception:
            return False

    def _on_leave(self, event=None):
        # Use the Leave event's own coordinates — they reflect where the mouse
        # was at the instant it left, so no async delay is needed.
        if event is not None:
            try:
                if self._coords_inside_group(event.x_root, event.y_root):
                    return   # moved to a sibling widget in the group
                if self._coords_inside_tip(event.x_root, event.y_root):
                    return   # moved onto the tooltip, or within it
            except Exception:
                pass
        self._cancel_and_hide()

    def _on_widget_destroy(self, event=None):
        if event is not None:
            # Remove only the specific widget that fired <Destroy>.
            # (<Destroy> propagates up, so event.widget may be a child of self._root.)
            self._widgets = [w for w in self._widgets if w is not event.widget]
            if event.widget is self._root:
                self._root = self._widgets[0] if self._widgets else None
        self._cancel_and_hide()

    def _cancel(self):
        if self._after_id:
            if self._root:
                try:
                    self._root.after_cancel(self._after_id)
                except Exception:
                    pass
            self._after_id = None

    def _cancel_and_hide(self, _event=None):
        self._cancel()
        if self._tip:
            try:
                self._tip.destroy()
            except Exception:
                pass
            self._tip = None

    def _show(self):
        self._after_id = None
        # Never replace a tooltip without closing it: one that is no longer
        # held in _tip can never be closed, and stays on the screen
        self._cancel_and_hide()
        text = self._text_fn()
        if not text:
            return
        try:
            x, y = self._root.winfo_pointerxy()
        except Exception:
            return
        self._tip = tk.Toplevel(self._root)
        self._tip.wm_overrideredirect(True)
        self._tip.wm_geometry(f"+{x + 14}+{y + 14}")
        tk.Label(self._tip, text=text, justify="left",
                 background="#ffffe0", relief="solid", borderwidth=1,
                 font=("TkDefaultFont", 9), padx=6, pady=4).pack()
        # The pointer can come to rest on the tooltip itself.  The group then
        # sees no Leave when it goes, if it goes from the tooltip straight out
        # of the group, so the tooltip has to watch for that itself
        self._tip.bind("<Leave>", self._on_leave)


# Python's tempfile names are "tmp" and eight characters from [a-z0-9_].  A
# photo stored on Piwigo under one of those got it from an upload that sent a
# tempfile, back when PhotosEditor did that -- the real name is in its title.
_TEMP_UPLOAD_NAME=re.compile(r"^tmp[a-z0-9_]{8}(\.|$)", re.IGNORECASE)


def _looks_like_temp_upload_name(name: str) -> bool:
    return bool(_TEMP_UPLOAD_NAME.match(name or ""))


PHOTO_BACKUP_DIR = "Photo Backups"

# The tools offered for "Use external image editor", and the one used last.
EXTERNAL_EDITORS_KEY = "external_editors"
EXTERNAL_EDITOR_LAST = "external_editor_last"

# Where to look the first time, so the list is not empty on a machine that
# already has something to edit with.  A pattern rather than a path because
# Photoshop puts its year in the folder name.
_EDITOR_SEARCH = (
    r"C:\Program Files\IrfanView\i_view64.exe",
    r"C:\Program Files (x86)\IrfanView\i_view64.exe",
    r"C:\Program Files\Adobe\Adobe Photoshop*\Photoshop.exe",
    r"C:\Program Files (x86)\Adobe\Adobe Photoshop*\Photoshop.exe",
)
# Executables whose own name says nothing about the program
_EDITOR_NAMES = {"i_view64": "IrfanView", "i_view32": "IrfanView"}

# Whatever Windows opens a .png with -- usually Photos, which has no .exe to
# point at and so cannot be added to the list like an ordinary program.
WINDOWS_DEFAULT = "*windows default*"

# Whether the reminder before opening, and the note afterwards, have been
# turned off.  In the state file: they are one user's habit, not a setting.
HINT_BEFORE_KEY = "external_edit_hint_hidden"
HINT_AFTER_KEY  = "external_edit_done_hidden"

# What to tell someone before they start, per tool.  The whole point is the
# file coming back, and every one of these is really the same instruction:
# save over what you were given.
_EDITOR_STEPS = {
    "irfanview":
        "Make your changes, then press Ctrl+S (File ▸ Save) and say Yes "
        "to overwriting the file.",
    "photoshop":
        "Make your changes, then File ▸ Save (Ctrl+S), keeping the PNG "
        "format if you are asked.\n\nIf you have added layers, use "
        "Layer ▸ Flatten Image first: PNG cannot hold layers.",
    "windows default":
        "Choose Edit image, make your changes, then Save — not Save as "
        "copy, which would leave the file here untouched.",
}
_EDITOR_STEPS_GENERIC = ("Save the file where it is, under the name it already "
                         "has.  A copy saved somewhere else will not come back.")


def _editor_instructions(path: str) -> str:
    """How to finish, in the words of the program being used."""
    return _EDITOR_STEPS.get(_editor_label(path).lower(), _EDITOR_STEPS_GENERIC)
# Builds to leave out of the list unless they are the only one installed
_EDITOR_SIDELINE = ("beta", "preview", "prerelease", "(test)")


def _pick_installed(pattern: str) -> str:
    """The one program a search pattern should contribute, or "".

    One, not all: Adobe leaves every year it has installed in place, and
    three entries called Photoshop are three ways to pick the wrong one.  The
    newest wins -- the names sort that way -- and a beta is passed over unless
    it is all there is, because an archive is not the place to find out what
    this year's beta does to a photograph.
    """
    matches = sorted((p for p in glob.glob(pattern) if os.path.isfile(p)),
                     reverse=True)
    if not matches:
        return ""
    released = [p for p in matches
                if not any(word in p.lower() for word in _EDITOR_SIDELINE)]
    return (released or matches)[0]


def _discover_external_editors() -> list:
    """Editors that are on this machine, for seeding an empty list.

    Only the two worth assuming: anything else the user adds themselves,
    which is the point of the Find-another-tool button.
    """
    found = []
    for pattern in _EDITOR_SEARCH:
        path = (_pick_installed(pattern) if "*" in pattern
                else (pattern if os.path.isfile(pattern) else ""))
        if path and path not in found:
            found.append(path)
    return found


def _editor_label(path: str) -> str:
    """What to call a tool in the list: its own name, unless that is a name
    only its installer could love."""
    if path == WINDOWS_DEFAULT:
        return "Windows default"
    stem = Path(path).stem
    return _EDITOR_NAMES.get(stem.lower(), stem)


def _file_fingerprint(path: "Path") -> tuple:
    """Enough to tell whether a file has been written since it was last
    looked at.  Size as well as time, because an editor that saves twice
    within a clock tick still changes the size."""
    try:
        stat = path.stat()
        return (stat.st_mtime_ns, stat.st_size)
    except OSError:
        return (0, 0)


def _export_for_external_edit(img: "Image.Image", folder: "Path",
                              filename: str) -> "Path":
    """Write the photo out for another program to work on.

    PNG, not JPEG: this is a round trip, and JPEG would cost a generation of
    quality on the way out and another on the way back.  The EXIF that PNG
    cannot carry is kept separately by the editor and goes to Piwigo from
    there, so nothing is lost by it.
    """
    folder.mkdir(parents=True, exist_ok=True)
    path = folder / (Path(_sanitize_filename(filename)).stem + ".png")
    out = img if img.mode in ("RGB", "RGBA", "L") else img.convert("RGB")
    out.save(path, format="PNG")
    return path


def _backup_path(folder: Path, filename: str) -> Path:
    """Where to put the pre-change copy of a photo called filename.

    The photo's own name, and if that is taken, the same name with
    " - Gen 01" before the extension, then " - Gen 02", and so on.  Nothing
    is ever overwritten: a photo edited three times leaves three backups, and
    the plain name is always the first one taken -- the furthest back.
    """
    stem, suffix = os.path.splitext(_sanitize_filename(filename))
    if not suffix:
        suffix = ".jpg"
    candidate = folder / f"{stem}{suffix}"
    generation = 0
    while candidate.exists():
        generation += 1
        candidate = folder / f"{stem} - Gen {generation:02d}{suffix}"
    return candidate


def _write_photo_backup(folder: Path, filename: str, data: bytes) -> Path:
    """Keep a copy of a photo as it stands, before PhotosEditor changes it.

    The bytes as they were downloaded, not a re-encode of them: a backup that
    has been through a JPEG encoder is not the photo that was there.
    """
    folder.mkdir(parents=True, exist_ok=True)
    path = _backup_path(folder, filename)
    path.write_bytes(data)
    return path


def _real_photo_filename(img_dict: dict, image_id) -> str:
    """The name to send this photo back to Piwigo under.

    Its stored file name, except when that is a tempfile's: the title kept the
    real one, and uploading under the temp name again would overwrite the last
    copy of it.  The extension is kept from the stored name, since a title
    often has none.
    """
    stored = img_dict.get("file") or img_dict.get("name") or f"{image_id}.jpg"
    if not _looks_like_temp_upload_name(stored):
        return stored
    title = (img_dict.get("name") or "").strip()
    if not title or _looks_like_temp_upload_name(title):
        return stored                       # nothing better survived
    return os.path.splitext(title)[0]+os.path.splitext(stored)[1]


def _format_setting(value) -> str:
    """A setting as a person would read it rather than as JSON spells it."""
    if value is None or value == "":
        return "(not set)"
    if isinstance(value, bool):
        return "Yes" if value else "No"
    if isinstance(value, int) and value >= 10000:
        return f"{value:,}"
    return str(value)


def _changed_field_labels(loaded: dict, now: dict, labels: dict) -> list:
    """Human labels of the custom fields that differ from how they loaded.

    `loaded` empty means nothing is on screen to have changed -- no photo has
    been loaded yet, or the editor has been cleared -- which is not the same as
    "everything was cleared", so it reports nothing rather than everything.
    """
    if not loaded:
        return []
    return [labels.get(key, key) for key, value in now.items()
            if value != loaded.get(key, "")]


def _logout(client) -> None:
    """Close a Piwigo session, whatever happened to the work it was doing.

    Always call this from a finally: an abandoned session sits on the server
    until it times out, and the failure path is exactly where it gets skipped.
    A logout that itself fails is not worth reporting -- the session will time
    out anyway, and raising here would mask the original error.
    """
    try:
        client.logout()
    except Exception as e:
        logger.debug(f"Ignoring failure to log out of Piwigo: {e}")


class _ServerOp:
    """One operation that changes things on Piwigo, registered while it runs.

    Exit checks the register so it can warn instead of killing an operation
    half-done, and asks through `cancel` for it to stop at a clean point --
    between photos, never in the middle of one.
    """

    def __init__(self, description: str):
        self.description = description
        self.cancel      = threading.Event()

    def __repr__(self):
        return f"<_ServerOp {self.description!r}>"


def _pick_derivative_url(img_dict: dict, preference: tuple) -> str:
    derivs = img_dict.get("derivatives", {})
    for key in preference:
        url = derivs.get(key, {}).get("url", "")
        if url:
            return url
    return ""


# ---------------------------------------------------------------------------
# ThumbnailPanel
# ---------------------------------------------------------------------------
class ThumbnailPanel:
    """A scrollable thumbnail grid with an embedded album hierarchy tree.

    Encapsulates all per-panel state: canvas, grid frame, caches, cells,
    and selected IDs.  PhotosEditor creates two instances (source / target)
    and wires them together via callbacks.
    """

    def __init__(self, parent: tk.Widget, root: tk.Tk, side: str,
                 thumb_size: tuple,
                 album_var: tk.StringVar,
                 count_var: tk.StringVar,
                 on_tree_select,        # (album_id, fullname) -> None
                 on_tree_populate,      # () -> None  (called after widget mapped)
                 on_tree_mutation,      # (action, album_id, fullname) -> None
                 set_status,            # (msg) -> None
                 on_cell_press,         # (event, img_dict, cell, side) -> None
                 on_cell_motion,        # (event, img_dict, cell, side) -> None
                 on_cell_release,       # (event, img_dict, cell, side) -> None
                 on_cell_double,        # (img_dict) -> None
                 on_grid_drop,          # (event, side) -> None
                 on_context_menu,       # (event, iid, img_dict, cell) -> None
                 ):
        self.root        = root
        self.side        = side
        self.thumb_size  = thumb_size
        self._on_tree_populate = on_tree_populate
        self._on_cell_press    = on_cell_press
        self._on_cell_motion   = on_cell_motion
        self._on_cell_release  = on_cell_release
        self._on_cell_double   = on_cell_double
        self._on_grid_drop     = on_grid_drop
        self._on_context_menu  = on_context_menu

        # Per-panel state
        self.album_images: list[dict] = []
        self.thumb_cache:  dict = {}   # image_id → PIL Image
        self.thumb_tk:     dict = {}   # image_id → PhotoImage (GC anchor)
        self.thumb_cells:  list = []   # ordered cell widgets
        self.img_labels:   dict = {}   # image_id → tk.Label
        self.cell_by_id:   dict = {}   # image_id → tk.Frame
        self.selected_ids: set  = set()
        self.shown_album_id: "int | None" = None
        self.loading_album_id: "int | None" = None  # the album on its way, if any
        self.load_gen: int = 0                      # incremented to cancel in-flight loads
        self._load_dlg: "tk.Toplevel | None" = None # active progress dialog, if any
        self._populated: bool = False               # the tree has been filled once

        self.frame = ttk.Frame(parent)
        self._build(album_var, count_var, on_tree_select, on_tree_mutation, set_status)

    # ── Properties delegating to the embedded AlbumTreeWidget ────────────────

    @property
    def tree(self):
        return self.atw.tree

    @property
    def tree_fullname_by_iid(self):
        return self.atw.tree_fullname_by_iid

    # ── UI construction ──────────────────────────────────────────────────────

    def _build(self, album_var: tk.StringVar, count_var: tk.StringVar,
               on_tree_select, on_tree_mutation, set_status):
        hpane = ttk.PanedWindow(self.frame, orient="horizontal")
        hpane.pack(fill="both", expand=True)
        self.hpane = hpane

        # ── Album hierarchy tree ─────────────────────────────────────────────
        tree_outer = ttk.LabelFrame(hpane, text="", padding=4)
        hpane.add(tree_outer, weight=2)

        def _cancel_current_load():
            """Another album is being picked: stop loading this one.

            Not when the selection lands back on the album already loading or
            shown.  Rebuilding the tree re-selects it, and that must not throw
            away photos that are still on their way -- which is a load
            cancelled and never asked for again, because the album has not
            actually changed and so nothing starts a new one.
            """
            try:
                sel = self.tree.selection()
            except Exception:
                sel = ()
            here = (self.loading_album_id if self.loading_album_id is not None
                    else self.shown_album_id)
            if here is not None and len(sel) == 1 and sel[0] == str(here):
                return
            self.load_gen += 1
            self.loading_album_id = None
            if self._load_dlg is not None:
                try: self._load_dlg.destroy()
                except Exception: pass
                self._load_dlg = None

        self.atw = AlbumTreeWidget(
            parent                = tree_outer,
            root                  = self.root,
            on_select             = on_tree_select,
            on_mutation           = on_tree_mutation,
            set_status            = set_status,
            select_delay_ms       = 750,
            on_selection_changing = _cancel_current_load,
            selectmode            = 'extended',   # multi-select for Download Album
        )
        self.atw.frame.pack(fill="both", expand=True)

        # ── Thumbnail grid ───────────────────────────────────────────────────
        thumb_outer = ttk.LabelFrame(hpane, text="", padding=4)
        hpane.add(thumb_outer, weight=3)

        top = ttk.Frame(thumb_outer)
        top.pack(fill="x", pady=(0, 4))
        ttk.Label(top, text="Album:").pack(side="left")
        ttk.Label(top, textvariable=album_var,
                  foreground="blue", anchor="w").pack(side="left", padx=(4, 0))
        ttk.Label(top, textvariable=count_var,
                  foreground="gray").pack(side="right", padx=4)

        container = ttk.Frame(thumb_outer)
        container.pack(fill="both", expand=True)

        self.canvas = tk.Canvas(container, bg="#2a2a2a", highlightthickness=0)
        vscroll = ttk.Scrollbar(container, orient="vertical",
                                command=self.canvas.yview)
        self.canvas.configure(yscrollcommand=vscroll.set)
        vscroll.pack(side="right", fill="y")
        self.canvas.pack(side="left", fill="both", expand=True)

        self.grid_frame = tk.Frame(self.canvas, bg="#2a2a2a")
        self._grid_win = self.canvas.create_window(0, 0, anchor="nw",
                                                   window=self.grid_frame)

        self.grid_frame.bind("<Configure>",   self._on_grid_resize)
        self.grid_frame.bind("<MouseWheel>",  self._on_mousewheel)
        self.canvas.bind("<Configure>",       self._on_canvas_resize)
        self.canvas.bind("<MouseWheel>",      self._on_mousewheel)
        self.canvas.bind("<ButtonRelease-1>",
                         lambda e: self._on_grid_drop(e, self.side))

        # Fill the tree once the panel is actually on screen -- but only the
        # first time.  A panel is mapped again every time a mode puts it back
        # in the pane, and rebuilding the tree then costs a re-read of the
        # hierarchy and re-selects the album, which is not free: it looks to
        # everything downstream like the album being picked again.
        self.frame.bind("<Map>", self._on_first_map, add="+")

    def _on_first_map(self, _event=None):
        if self._populated:
            return
        self._populated = True
        self.root.after(50, self._on_tree_populate)

    # ── Grid helpers ─────────────────────────────────────────────────────────

    def _on_grid_resize(self, _event=None):
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _on_canvas_resize(self, event):
        self.canvas.itemconfigure(self._grid_win, width=event.width)
        self.reflow()

    def _on_mousewheel(self, event):
        self.canvas.yview_scroll(-1 * (event.delta // 120), "units")

    def reflow(self):
        if not self.thumb_cells:
            return
        canvas_w = self.canvas.winfo_width()
        if canvas_w < 10:
            canvas_w = self.thumb_size[0] + 20
        cols = max(1, canvas_w // (self.thumb_size[0] + 16))
        for idx, cell in enumerate(self.thumb_cells):
            r, c = divmod(idx, cols)
            cell.grid(row=r, column=c, padx=4, pady=4, sticky="n")

    def clear(self):
        for cell in self.thumb_cells:
            cell.destroy()
        self.thumb_cells.clear()
        self.thumb_cache.clear()
        self.thumb_tk.clear()
        self.img_labels.clear()
        self.cell_by_id.clear()
        self.selected_ids.clear()
        self.album_images.clear()
        self.canvas.yview_moveto(0)

    # ── Cell creation ─────────────────────────────────────────────────────────

    def add_cell(self, image_id: int, img_dict: dict):
        pil = self.thumb_cache.get(image_id)
        if pil is None:
            return
        tk_img = ImageTk.PhotoImage(pil)
        self.thumb_tk[image_id] = tk_img

        name = img_dict.get("name") or img_dict.get("file") or f"#{image_id}"
        cell = tk.Frame(self.grid_frame, bg="#3a3a3a", relief="flat",
                        padx=2, pady=2, cursor="hand2")
        img_lbl = tk.Label(cell, image=tk_img, bg="#3a3a3a", cursor="hand2")
        img_lbl.pack()
        self.img_labels[image_id] = img_lbl
        self.cell_by_id[image_id] = cell
        name_lbl = tk.Label(cell, text=_truncate(name, 20),
                            bg="#3a3a3a", fg="#dddddd",
                            font=("TkDefaultFont", 8), anchor="center",
                            wraplength=self.thumb_size[0])
        name_lbl.pack(fill="x")

        def _tip_text(d=img_dict, iid=image_id):
            parts = []
            fname = (d.get("file") or d.get("name") or f"#{iid}").strip()
            if fname:
                parts.append(fname)
            caption = (d.get("comment") or "").strip()
            if caption:
                parts.append(f"Caption: {caption}")
            return "\n".join(parts)

        tip = _Tooltip(_tip_text)
        side = self.side
        for w in (cell, img_lbl, name_lbl):
            w.bind("<ButtonPress-1>",
                   lambda e, d=img_dict, c=cell: self._on_cell_press(e, d, c, side))
            w.bind("<B1-Motion>",
                   lambda e, d=img_dict, c=cell: self._on_cell_motion(e, d, c, side))
            w.bind("<ButtonRelease-1>",
                   lambda e, d=img_dict, c=cell: self._on_cell_release(e, d, c, side))
            w.bind("<Double-Button-1>",
                   lambda e, d=img_dict: self._on_cell_double(d))
            w.bind("<Enter>",
                   lambda e, iid=image_id, c=cell: self._enter(iid, c))
            w.bind("<Leave>",
                   lambda e, iid=image_id, c=cell: self._leave(iid, c))
            w.bind("<Button-3>",
                   lambda e, iid=image_id, d=img_dict, c=cell:
                       self._on_context_menu(e, iid, d, c))
            w.bind("<MouseWheel>", self._on_mousewheel)
            tip.attach(w)

        self.thumb_cells.append(cell)
        self.reflow()

    def _enter(self, image_id, cell: tk.Frame):
        if image_id not in self.selected_ids:
            cell.configure(bg="#5a5a5a", relief="raised")

    def _leave(self, image_id, cell: tk.Frame):
        if image_id not in self.selected_ids:
            cell.configure(bg="#3a3a3a", relief="flat")

    def update_thumbnail(self, image_id: int, pil, tk_img):
        """Replace the cached image and update the label in-place."""
        lbl = self.img_labels.get(image_id)
        if lbl is not None:
            self.thumb_cache[image_id] = pil
            self.thumb_tk[image_id]    = tk_img
            lbl.configure(image=tk_img)


# ---------------------------------------------------------------------------
# Main application
# ---------------------------------------------------------------------------
class PhotosEditor:
    _MONTH_MAP      = DateUtils.MONTH_MAP
    _2DY_CUTOFF     = DateUtils.TWO_DIGIT_CUTOFF
    _DATE_MIN_YEAR  = DateUtils.DATE_MIN_YEAR
    _DATE_MAX_YEAR  = DateUtils.DATE_MAX_YEAR

    def __init__(self, root: tk.Tk):
        self.root = root
        self.root.title("FANAC.org Photos Editor")
        self.root.geometry("1400x820")
        self.root.minsize(800, 500)

        # Title-bar/taskbar icon (bundled into the exe via the .spec); harmless no-op if missing or bad
        try:
            self.root.iconbitmap(str(Path(getattr(sys, "_MEIPASS", _SCRIPT_DIR)) / "PhotosEditor.ico"))
        except Exception:
            pass

        # ── persistent state ────────────────────────────────────────────────
        self._state = _load_state()
        _migrate_ss_review_dir(self._state)     # it is a setting now, not state

        # 1.5-inch thumbnails sized to the actual display DPI
        _sz = max(100, int(root.winfo_fpixels('1.5i')))
        self._thumb_size = (_sz, _sz)

        # ── album state ────────────────────────────────────────────────────────
        self.current_album_id:   int | None = None
        self.current_album_name: str        = ""
        self.target_album_id:    int | None = None
        self.target_album_name:  str        = ""
        # Saved IDs from previous session (consumed by _populate_*_hierarchy_tree)
        self._saved_album_id:          int | None = None
        self._saved_album_name:        str        = ""
        self._saved_target_album_id:   int | None = None
        self._saved_target_album_name: str        = ""

        # ── drag-and-drop / selection state ─────────────────────────────────
        self._drag_batch:           list        = []     # list of img_dict being dragged
        self._drag_is_copy:         bool        = False
        self._drag_source_side:     str         = 'left' # 'left' | 'right'
        self._drag_window:          tk.Toplevel | None = None
        self._drag_tk_ref:          "ImageTk.PhotoImage | None" = None
        self._drag_op_label:        "tk.Label | None" = None
        self._drag_hover_label:     "tk.Label | None" = None
        self._press_pos:            tuple | None = None
        self._move_undo_stack:      list        = []     # undo records for drag-and-drop ops
        self._double_click_pending: bool        = False  # suppress spurious release after dbl-click
        # ── album drag state ────────────────────────────────────────────────
        self._album_drag_id:         int | None              = None
        self._album_drag_fullname:   str                     = ""
        self._album_drag_src_panel:  "ThumbnailPanel | None" = None
        self._album_drag_window:     tk.Toplevel | None      = None
        self._album_drag_label:      tk.Label     | None     = None
        self._album_drag_motion_id:  str                     = ""
        self._album_drag_release_id: str                     = ""
        # Which of the three modes is showing, and whether the second
        # thumbnail panel is up.  Only Move and Copy Photos wants both panels,
        # so the two travel together -- but they are not the same thing as the
        # window's own "zoomed", which is whether it is maximised.
        self._mode:                str          = MODE_MOVE
        self._two_panel:           bool         = True
        self._mode_sash:           dict         = {}   # divider, per mode
        self._editor_sash_set:     bool         = False

        # ── editor / viewer state ───────────────────────────────────────────
        self._viewer_image:        Image.Image | None = None
        self._viewer_tk:           ImageTk.PhotoImage | None = None
        self._current_image_dict:  dict | None = None
        self._editor_load_id:      int | None = None   # the photo being fetched for the editor
        self._loaded_fields:       dict = {}   # custom fields as the photo loaded
        self._loaded_full_size:    bool = True # False if only a derivative loaded
        self._caption_editor_open: bool  = False
        self._photo_edited:        bool  = False  # unsaved edits since last load/upload
        self._crop_start:          tuple | None = None
        self._crop_rect_id:        int   | None = None
        self._photo_display_rect:  tuple | None = None  # (x0,y0,x1,y1) on canvas
        self._edit_history:        list        = []     # stack of PIL Images for undo

        # ── custom-fields state (mirrors PhotosUploader) ────────────────────
        self.custom_data:    dict = {}   # image_id → {field: value}
        self._field_links:   list = []
        self.persist_vars:   dict = {}
        self._exif_data:     dict = {}   # kept for field-link machinery
        self._orig_exif:     bytes = b"" # the photo's own EXIF, as downloaded
        self._orig_bytes:    bytes = b"" # the photo's own file, as downloaded
        self._field_validity = {'date': False, 'caption': False}

        # ── tk variables ────────────────────────────────────────────────────
        self.status_var           = tk.StringVar(value="Ready")
        self.album_var            = tk.StringVar(value="(none)")
        self.target_album_var     = tk.StringVar(value="(none)")
        self.photo_label_var      = tk.StringVar(value="No photo selected")
        self.photo_dim_var        = tk.StringVar(value="")
        self.url_var              = tk.StringVar(value="")
        self.thumb_count_var      = tk.StringVar(value="")
        self.target_thumb_count_var = tk.StringVar(value="")
        self.custom_vars:    dict = {}
        self._tag_cache:     list = [None]  # in-memory tag cache shared across tag picker opens

        # ── photo restoration state ─────────────────────────────────────────
        self._restoration_base:    Image.Image | None = None
        self._restore_after_id:    str | None         = None
        self._restore_generation:  int                = 0
        self._resetting_sliders:   bool               = False
        self._restore_exposure_var = tk.DoubleVar(value=0.0)
        self._restore_contrast_var = tk.DoubleVar(value=0.0)
        self._restore_red_var      = tk.DoubleVar(value=0.0)
        self._restore_sharpen_var  = tk.DoubleVar(value=0.0)

        # ── editor dialog (built lazily on first double-click) ───────────────

        # ── Review SS Comments mode state ───────────────────────────────────
        self._ss_source             = ""    # where the reports on screen came from
        self._ss_groups:       list = []    # unreviewed records, one list per photo
        self._ss_group_index:  int  = 0
        self._ss_rows:         list = []    # faces of the photo under review
        self._ss_columns:      list = []    # its reports, as shown
        self._ss_hidden:       int  = 0     # its faces too small to be worth showing
        self._ss_row_cells:    list = []    # each row's widgets, for the hover tint
        self._ss_cell_vars:    list = []    # the name cells' variables, kept alive
        self._ss_face_thumbs:  dict = {}    # face key -> its (plain, lit) pictures
        self._ss_expanded           = None  # the name cell opened out by a click
        self._ss_expanded_grid:dict = {}    # where it sat before it was opened
        self._ss_header_canvas      = None  # the headings, frozen above the rows
        self._ss_header_frame       = None
        self._ss_hover              = None  # the face row under the pointer, if any
        self._relaunch_on_exit      = False # a setting asked for a restart
        self._ss_load_gen:     int  = 0     # invalidates in-flight record loads
        self._ss_face_hl_ids:  list = []    # canvas rings over the hovered face

        # Operations changing things on Piwigo, while they are running
        self._in_flight: list = []

        self._build_ui()
        self._restore_state()

        self.root.protocol("WM_DELETE_WINDOW", self._on_close)
        self.root.bind("<F5>", self._on_f5_refresh)
        self.root.bind("<Escape>", lambda e: self._on_close())  # same as the Exit button
        # The editor's shortcuts.  Bound once, to the window: there is one
        # editor and it is always built, so which mode is showing decides
        # whether they have anything to act on -- rather than the bindings
        # being put on and taken off as modes change, which used to take other
        # handlers for the same key down with them.
        self.root.bind("<Control-z>", self._on_ctrl_z)
        self.root.bind("<Control-u>", lambda e: self._upload_current_photo())
        self.root.bind("<Control-s>", lambda e: self._upload_current_photo())
        self.root.bind("<Control-y>", lambda e: self._crop_photo())
        self.root.bind("<Control-i>", lambda e: self._open_in_irfanview())
        self.root.bind("<Control-l>", lambda e: self._insert_lr_prefix(replace=False))
        self.root.bind("<Control-L>", lambda e: self._insert_lr_prefix(replace=True))
        self.root.bind("<Control-n>", lambda e: self._toggle_needs_id_tag())
        self.root.bind("<Control-h>", lambda e: self._show_shortcuts_help())
        # Only Review Comments walks photos with the arrows; _ss_arrow_step
        # does nothing in the other two modes.
        self.root.bind("<Left>",  self._ss_arrow_step)
        self.root.bind("<Right>", self._ss_arrow_step)
        self._ctrl_held: bool = False
        self.root.bind("<KeyPress-Control_L>",   lambda e: setattr(self, '_ctrl_held', True),  add="+")
        self.root.bind("<KeyPress-Control_R>",   lambda e: setattr(self, '_ctrl_held', True),  add="+")
        self.root.bind("<KeyRelease-Control_L>", lambda e: setattr(self, '_ctrl_held', False), add="+")
        self.root.bind("<KeyRelease-Control_R>", lambda e: setattr(self, '_ctrl_held', False), add="+")

        # Refresh album hierarchy from Piwigo on every startup
        self.root.after(200, self._refresh_hierarchy_on_startup)

    # -----------------------------------------------------------------------
    # UI construction
    # -----------------------------------------------------------------------
    def _build_ui(self):
        # ── toolbar ──────────────────────────────────────────────────────────
        toolbar = ttk.Frame(self.root, padding=(4, 2))
        toolbar.pack(side="top", fill="x")

        ttk.Button(toolbar, text="Settings…",
                   command=self._show_settings).pack(side="left", padx=2)

        ttk.Button(toolbar, text="Exit",
                   command=self._on_close).pack(side="right", padx=2)

        # ── the three modes, as tabs ──────────────────────────────────────────
        # The pages are empty on purpose: a Tk widget belongs to one parent for
        # life, so real pages would mean either a second copy of the thumbnail
        # panels or destroying and rebuilding them on every switch.  The strip
        # names the modes; what they show is packed below it and swapped in and
        # out, which is how one set of panels serves all three.
        self._build_mode_tabs()

        # ── main pane ─────────────────────────────────────────────────────────
        self._main_pane = ttk.PanedWindow(self.root, orient="horizontal")
        self._main_pane.pack(side="top", fill="both", expand=True, padx=4, pady=4)

        self._source_panel = ThumbnailPanel(
            parent           = self._main_pane,
            root             = self.root,
            side             = 'left',
            thumb_size       = self._thumb_size,
            album_var        = self.album_var,
            count_var        = self.thumb_count_var,
            on_tree_select   = self._on_source_album_selected_from_tree,
            on_tree_populate = self._populate_source_hierarchy_tree,
            on_tree_mutation = lambda action, aid, fn: self._refresh_hierarchy_on_startup(),
            set_status       = self.set_status,
            on_cell_press    = self._on_cell_press,
            on_cell_motion   = self._on_cell_motion,
            on_cell_release  = self._on_cell_release,
            on_cell_double   = self._on_cell_double,
            on_grid_drop     = self._on_grid_drop,
            on_context_menu  = self._on_source_context_menu,
        )
        self._main_pane.add(self._source_panel.frame, weight=2)

        self._target_panel = ThumbnailPanel(
            parent           = self._main_pane,
            root             = self.root,
            side             = 'right',
            thumb_size       = self._thumb_size,
            album_var        = self.target_album_var,
            count_var        = self.target_thumb_count_var,
            on_tree_select   = self._on_target_album_selected_from_tree,
            on_tree_populate = self._populate_hierarchy_tree,
            on_tree_mutation = lambda action, aid, fn: self._refresh_hierarchy_on_startup(),
            set_status       = self.set_status,
            on_cell_press    = self._on_cell_press,
            on_cell_motion   = self._on_cell_motion,
            on_cell_release  = self._on_cell_release,
            on_cell_double   = self._on_cell_double,
            on_grid_drop     = self._on_grid_drop,
            on_context_menu  = self._on_target_context_menu,
        )
        self._main_pane.add(self._target_panel.frame, weight=2)

        # The editor, and the review's report panel, live in the same pane as
        # the two thumbnail panels.  All four are built once and never
        # destroyed: a mode is which two of them are shown, so nothing has to
        # be torn down and put back, and nothing is left holding a widget that
        # has gone.  A Tk widget cannot be reparented, which is exactly why
        # they are all children of this one pane.
        self._editor_host = ttk.Frame(self._main_pane)
        self._build_editor_dialog_content(self._editor_host)
        self._ss_record_host = ttk.LabelFrame(self._main_pane,
                                              text="SlideShow Record", padding=6)
        self._build_ss_record_panel(self._ss_record_host)
        self._clear_editor()

        # Wire album-drag callbacks into each panel's tree widget.
        src, tgt = self._source_panel, self._target_panel
        src.atw._on_album_drag_start = (
            lambda aid, fn, x, y: self._on_album_drag_start(src, aid, fn, x, y))
        tgt.atw._on_album_drag_start = (
            lambda aid, fn, x, y: self._on_album_drag_start(tgt, aid, fn, x, y))

        # Add "Download Album" to the RMB menu of both album trees.
        src.atw._extend_rmb_menu = (
            lambda menu, aid, node, atw=src.atw:
                self._extend_album_tree_menu(atw, menu, aid, node))
        tgt.atw._extend_rmb_menu = (
            lambda menu, aid, node, atw=tgt.atw:
                self._extend_album_tree_menu(atw, menu, aid, node))

        # ── status bar ───────────────────────────────────────────────────────
        status_bar = ttk.Frame(self.root, relief="sunken")
        status_bar.pack(side="bottom", fill="x")
        ttk.Label(status_bar, textvariable=self.status_var,
                  anchor="w").pack(side="left", padx=6, pady=2)

    # ── The editor: the Edit Photos tab, opened by double-clicking a thumbnail ──
    def _open_photo_in_editor(self, img_dict: dict) -> bool:
        """Show a photo in the editor, going to Edit Photos to do it.  False
        if the user chose to stay with the photo they have.

        There is one editor and it lives in a tab, so a double-click in Move
        and Copy Photos goes there rather than opening a window of its own.
        """
        if self._mode != MODE_EDIT:
            if not self._may_leave_mode(MODE_EDIT):
                return False
            self._show_mode(MODE_EDIT)
        else:
            self._save_current_custom_fields()  # preserve edits before wipe
            # One click in Edit Photos opens a photo, so one click must not
            # silently throw away the edits to the photo already there
            if not self._confirm_discard_edits(action="Open another photo"):
                return False
            self._clear_editor()   # wipe previous image before new one loads
        self._on_thumb_click(img_dict)
        return True

    def _close_editor(self):
        """The editor's Close button: done with this photo, back to the album.

        In Review Comments the editor is half the mode rather than something
        opened on top of it, so there is nothing there to close.
        """
        if self._mode != MODE_EDIT:
            return
        self._save_current_custom_fields()
        if not self._confirm_discard_edits(action="Close"):
            return
        self._show_mode(MODE_MOVE)
        # Refresh the thumbnail in whichever grid it came from.
        self._refresh_current_thumbnail()

    def _build_editor_dialog_content(self, dlg: "tk.Toplevel | ttk.Frame"):
        """Populate the editor's container (the Photo Editor Toplevel, or the
        left half of the Review SS Comments split screen) with all editor widgets."""
        # Vertical pane: photo viewer (top) / custom fields (bottom)
        vpane = ttk.PanedWindow(dlg, orient="vertical")
        vpane.pack(fill="both", expand=True)
        self._editor_vpane = vpane

        # ── Top pane: Photo display ───────────────────────────────────────────
        viewer_frame = ttk.LabelFrame(vpane, text="Photo Editor", padding=4)
        vpane.add(viewer_frame, weight=13)

        # Left column: photo name, dimensions, source URL
        left_col = ttk.Frame(viewer_frame)
        left_col.pack(side="left", fill="y", padx=(0, 6))

        _bg = ttk.Style().lookup("TFrame", "background") or "SystemButtonFace"
        tk.Entry(left_col, textvariable=self.photo_label_var,
                 font=("TkDefaultFont", 9, "italic"),
                 state="readonly", relief="flat", bd=0,
                 highlightthickness=0,
                 readonlybackground=_bg).pack(fill="x", pady=(0, 2))

        ttk.Label(left_col, textvariable=self.photo_dim_var,
                  anchor="w").pack(fill="x", pady=(0, 6))

        url_label = ttk.Label(left_col, textvariable=self.url_var,
                              font=("TkDefaultFont", 8),
                              anchor="nw", justify="left",
                              wraplength=220, foreground="gray")
        url_label.pack(fill="x")

        def _update_url_wraplength(event):
            url_label.configure(wraplength=max(event.width - 4, 50))
        url_label.bind("<Configure>", _update_url_wraplength)

        # Right column: canvas
        right_col = ttk.Frame(viewer_frame)
        right_col.pack(side="left", fill="both", expand=True)

        self.canvas = tk.Canvas(right_col, bg="#1a1a1a", cursor="crosshair",
                                height=200)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>",        self._on_canvas_resize)
        self.canvas.bind("<Button-3>",         self._on_photo_context_menu)
        self.canvas.bind("<Control-Button-1>", self._open_caption_editor)
        self.canvas.bind("<Double-Button-1>",  self._open_caption_editor)
        self.canvas.bind("<Button-1>",         self._on_crop_start)
        self.canvas.bind("<B1-Motion>",        self._on_crop_drag)
        self.canvas.bind("<ButtonRelease-1>",  self._on_crop_release)
        self.canvas.bind("<Escape>",           self._on_canvas_escape)
        # Reviewing: pointing at a face on the photo lights its row on the
        # right, the mirror of pointing at the row to ring the face.  Plain
        # Motion does not fire while a crop is being dragged, which uses B1.
        self.canvas.bind("<Motion>", self._ss_on_canvas_motion, add="+")
        self.canvas.bind("<Leave>",  lambda e: self._ss_set_hover(None), add="+")
        self.canvas.bind("<Button-1>", self._ss_collapse_cell, add="+")

        def _enforce_canvas_min_width(event):
            min_w = int(event.width * 0.60)
            if self.canvas.winfo_width() < min_w:
                self.canvas.configure(width=min_w)
        right_col.bind("<Configure>", _enforce_canvas_min_width)

        # ── Bottom pane: lower container (Custom Fields + Editing Tools) ────────
        lower_frame = ttk.Frame(vpane)
        vpane.add(lower_frame, weight=17)

        custom_frame = ttk.LabelFrame(lower_frame, text="Custom Fields", padding=6)
        custom_frame.pack(fill="x")

        # "Persist" column header
        ttk.Label(custom_frame, text="Persist", anchor="center").grid(
            row=0, column=1, sticky="ew", pady=2)

        for i, (key, label) in enumerate(CUSTOM_FIELDS):
            row = i + 1
            ttk.Label(custom_frame, text=label + ":", width=22, anchor="e").grid(
                row=row, column=0, sticky="e", pady=2, padx=(0, 4))

            persist_var = tk.BooleanVar(value=False)
            ttk.Checkbutton(custom_frame, variable=persist_var).grid(
                row=row, column=1, sticky="w", padx=4, pady=2)
            self.persist_vars[key] = persist_var

            if key == 'comments':
                txt = tk.Text(custom_frame, height=3, width=40, wrap="word",
                              font=("TkDefaultFont", 9))
                txt.grid(row=row, column=2, sticky="ew", pady=2)
                self.custom_vars[key] = txt
            elif key == 'tags':
                var = tk.StringVar()
                tag_frame = ttk.Frame(custom_frame)
                tag_frame.grid(row=row, column=2, sticky="ew", pady=2)
                tag_frame.columnconfigure(0, weight=1)
                ttk.Entry(tag_frame, textvariable=var, state='readonly').grid(
                    row=0, column=0, sticky="ew")
                ttk.Button(tag_frame, text="…", width=3,
                           command=self._open_tag_picker).grid(
                    row=0, column=1, padx=(2, 0))
                self.custom_vars[key] = var
            else:
                var = tk.StringVar()
                if key == 'date_of_photo':
                    entry = tk.Entry(custom_frame, textvariable=var, width=40)
                    self.date_entry = entry
                else:
                    entry = ttk.Entry(custom_frame, textvariable=var, width=40)
                entry.grid(row=row, column=2, sticky="ew", pady=2)
                self.custom_vars[key] = var
        custom_frame.columnconfigure(2, weight=1)

        # ── Bidirectional field links ─────────────────────────────────────────
        self._field_links = []   # reset before registering
        self._register_field_link(
            custom_key='photo_source', exif_key='Artist',
            iptc_tag=(2, 80), validate_fn=None)
        self._register_field_link(
            custom_key='date_of_photo', exif_key='Date Created',
            iptc_tag=(2, 55), validate_fn=self._parse_date)
        self.custom_vars['date_of_photo'].trace_add(
            'write', lambda *_: self._validate_date_field())
        self._register_field_link(
            custom_key='tags', exif_key=None,
            iptc_tag=(2, 25), validate_fn=None)

        def _on_comments_changed(_event=None):
            self._validate_caption_field()
            self.custom_vars['comments'].edit_modified(False)
        self.custom_vars['comments'].bind('<<Modified>>', _on_comments_changed)

        # ── Editing Tools ─────────────────────────────────────────────────────
        tools_frame = ttk.LabelFrame(lower_frame, text="Editing Tools", padding=6)
        tools_frame.pack(fill="x", pady=(4, 0))

        # Single row – Rotate | Crop | Undo
        row1 = ttk.Frame(tools_frame)
        row1.pack(fill="x", pady=(0, 4))
        ttk.Label(row1, text="Rotate:").pack(side="left", padx=(0, 6))
        self.rotate_right_btn = ttk.Button(row1, text="↻ 90° Right",
                   command=lambda: self._rotate_photo(90), state="disabled")
        self.rotate_right_btn.pack(side="left", padx=2)
        self.rotate_left_btn = ttk.Button(row1, text="↺ 90° Left",
                   command=lambda: self._rotate_photo(-90), state="disabled")
        self.rotate_left_btn.pack(side="left", padx=2)
        self.rotate_180_btn = ttk.Button(row1, text="↷ 180°",
                   command=lambda: self._rotate_photo(180), state="disabled")
        self.rotate_180_btn.pack(side="left", padx=2)
        ttk.Label(row1, text="").pack(side="left", padx=16)   # spacer
        self.crop_btn = ttk.Button(row1, text="Crop", command=self._crop_photo,
                                   state="disabled")
        self.crop_btn.pack(side="left", padx=2)
        ttk.Label(row1, text="").pack(side="left", padx=16)   # spacer
        self.undo_btn = ttk.Button(row1, text="Undo", command=self._undo_edit,
                                   state="disabled")
        self.undo_btn.pack(side="left", padx=2)
        self.revert_btn = ttk.Button(row1, text="Revert", command=self._revert_photo,
                                     state="disabled")
        self.revert_btn.pack(side="left", padx=2)

        # ── Photo Restoration ─────────────────────────────────────────────────
        restore_frame = ttk.LabelFrame(lower_frame, text="Photo Restoration", padding=6)
        restore_frame.pack(fill="x", pady=(4, 0))

        # Left column: sliders  |  Right column: buttons
        sliders_col = ttk.Frame(restore_frame)
        sliders_col.pack(side="left", fill="x", expand=True)

        btns_col = ttk.Frame(restore_frame)
        btns_col.pack(side="left", fill="y", padx=(8, 0))

        _restore_sliders = [
            ("Exposure",  self._restore_exposure_var, -100, 100),
            ("Contrast",  self._restore_contrast_var, -100, 100),
            # Both ways: right takes red out of an orange scan, left puts it
            # back into one that came out cold.
            ("Red cast",  self._restore_red_var,      -100, 100),
            ("Sharpen",   self._restore_sharpen_var,     0, 100),
        ]
        self._restore_val_vars = {}
        for label, dvar, lo, hi in _restore_sliders:
            row = ttk.Frame(sliders_col)
            row.pack(fill="x", pady=1)
            ttk.Label(row, text=f"{label}:", width=9, anchor="e").pack(
                side="left", padx=(0, 4))
            val_var = tk.StringVar(value="0")
            self._restore_val_vars[label] = val_var
            ttk.Label(row, textvariable=val_var, width=4,
                      anchor="e").pack(side="right")
            def _cmd(v, vv=val_var, dv=dvar):
                vv.set(str(int(float(v))))
                self._on_restoration_change()
            ttk.Scale(row, from_=lo, to=hi, orient="horizontal",
                      variable=dvar, command=_cmd).pack(
                          side="left", fill="x", expand=True)

        if not PhotoRestoration.CV2_AVAILABLE:
            ttk.Label(btns_col, text="(requires\nopencv-python)",
                      foreground="red", justify="center").pack(pady=(0, 4))
        self._auto_colour_btn = ttk.Button(btns_col, text="Auto\nColour",
                                           command=self._auto_colour)
        self._auto_colour_btn.pack(pady=(0, 4))
        _Tooltip(lambda: "Set Red cast from the photo itself, by measuring how "
                         "far its\nreds and blues have drifted apart.  The "
                         "other sliders are left alone."
                 ).attach(self._auto_colour_btn)
        ttk.Button(btns_col, text="Revert\nRestoration",
                   command=self._reset_restoration).pack()

        # ── Dialog action buttons (Upload / Close) ────────────────────────────
        # Centred under the restoration sliders -- the Sharpen line is the
        # bottom one -- rather than hugging the left edge.  The tail on the
        # right takes the width of the Revert Restoration column above it, so
        # the centre the buttons sit on is the sliders' centre, and stays so
        # however that button is sized.
        # In lower_frame rather than in dlg, so it follows the sliders directly
        # instead of being pushed to the foot of the editor: the spare height in
        # this pane then falls below the buttons instead of above them.
        action_bar = ttk.Frame(lower_frame, padding=(8, 4))
        action_bar.pack(fill="x")
        buttons_area = ttk.Frame(action_bar)
        buttons_area.pack(side="left", fill="x", expand=True)
        tail = ttk.Frame(action_bar, width=0)
        tail.pack(side="left", fill="y", padx=(8, 0))
        btns_col.bind("<Configure>",
                      lambda e, t=tail: t.configure(width=e.width))
        centred = ttk.Frame(buttons_area)
        centred.pack(anchor="center")

        self.upload_photo_btn = tk.Button(
            centred, text="⬆ Upload to Piwigo",
            command=self._upload_current_photo,
            background="#add8e6",
            font=("TkDefaultFont", 10, "bold"),
            state="disabled")
        self.upload_photo_btn.pack(side="left", padx=(0, 8))

        ttk.Button(centred, text="Close",
                   command=self._close_editor).pack(side="left")

        dlg.after(100, self._set_initial_sash_positions)

    # -----------------------------------------------------------------------
    # State / geometry
    # -----------------------------------------------------------------------
    def _restore_state(self):
        geo = self._state.get("geometry", "")
        if geo:
            try:
                geo = _geometry_on_screen(self.root, geo)   # never restore onto a monitor that's gone
                self.root.geometry(geo)
                # Let the size take effect before any maximising below, so that
                # Windows records it as the rectangle to restore to; without this
                # un-maximising lands the window at an arbitrary cascade position
                self.root.update_idletasks()
            except Exception:
                pass
        # Restore maximised-ness after the size, so that un-maximising later
        # gives back the saved window rather than something arbitrary
        if self._state.get("zoomed"):
            self.root.after(0, lambda: self._set_zoomed(True))
        sash_frac = self._state.get("sash_frac", None)
        if sash_frac is not None:
            self._mode_sash[MODE_MOVE] = float(sash_frac)
            self.root.after(200, lambda f=float(sash_frac): self._apply_main_sash_frac(f))
        # Stash saved album IDs so tree-population methods can restore them.
        # Do NOT load photos here — _populate_*_hierarchy_tree() will trigger
        # the load after confirming the album still exists in the hierarchy.
        album_id   = self._state.get("album_id",   None)
        album_name = self._state.get("album_name", "")
        if album_id is not None:
            self._saved_album_id   = album_id
            self._saved_album_name = album_name
        target_id   = self._state.get("target_album_id",   None)
        target_name = self._state.get("target_album_name", "")
        if target_id is not None:
            self._saved_target_album_id   = target_id
            self._saved_target_album_name = target_name
        # The mode last in use.  After the albums above, and deferred, so that
        # the window and its panels exist before a mode rearranges them.
        mode = self._state.get(MODE_KEY, MODE_MOVE)
        if mode in _MODES and mode != self._mode:
            self.root.after(250, lambda m=mode: self._show_mode(m))

    # ── Maximised state ──────────────────────────────────────────────────────
    # Tk reports a maximised window's geometry as its maximised size, and setting
    # that size back only makes a normal window that happens to fill the screen.
    # So the maximised-ness is saved separately, and _on_close un-maximises the
    # window just before exit to read the size it would restore to.
    @staticmethod
    def _is_zoomed(win) -> bool:
        try:
            if win.state() == "zoomed":                  # Windows
                return True
        except Exception:
            pass
        try:
            return bool(win.attributes("-zoomed"))       # X11
        except Exception:
            return False

    def _set_zoomed(self, on: bool):
        try:
            self.root.state("zoomed" if on else "normal")
            return
        except Exception:
            pass
        try:
            self.root.attributes("-zoomed", on)
        except Exception:
            pass

    def _min_sash_px(self) -> int:
        """Minimum pixel width for any panel: max(10% of app width, 150 px)."""
        try:
            return max(int(self.root.winfo_width() * 0.10), 150)
        except Exception:
            return 150

    def _apply_main_sash_frac(self, frac: float):
        """Set the main horizontal sash from a fraction; retries until layout is ready."""
        total = self._main_pane.winfo_width()
        if total < 50:
            self.root.after(30, lambda: self._apply_main_sash_frac(frac))
            return
        min_px   = self._min_sash_px()
        min_frac = min_px / total if total > 0 else 0.10
        frac     = max(min_frac, min(1.0 - min_frac, frac))
        try:
            self._main_pane.sashpos(0, round(total * frac))
        except Exception:
            pass

    def _apply_sub_sash(self, hpane: "ttk.PanedWindow", raw_pos: int, attempt: int = 0):
        """Apply a tree-column sash within a sub-panel, enforcing min_px on both sides.
        Retries if the panel hasn't settled to a usable width yet."""
        try:
            min_px  = self._min_sash_px()
            panel_w = hpane.winfo_width()
            if panel_w < 2 * min_px and attempt < 8:
                self.root.after(25, lambda: self._apply_sub_sash(hpane, raw_pos, attempt + 1))
                return
            if panel_w >= 2 * min_px:
                pos = max(min_px, min(panel_w - min_px, raw_pos))
            else:
                pos = max(min_px, raw_pos)
            hpane.sashpos(0, pos)
        except Exception:
            pass

    def _set_initial_sash_positions(self, tries: int = 0):
        """Give the photo viewer ~43% of the editor's height.

        The editor is built at start-up but not shown until a mode calls for
        it, and a pane that is not shown has no height to divide -- so this
        gives up rather than polling for ever, and is asked again when the
        editor first appears.  Done once: after that the divider is where the
        user left it.
        """
        if self._editor_sash_set:
            return
        total = self._editor_vpane.winfo_height()
        if total < 50:
            if tries < 20:
                self.root.after(50,
                                lambda: self._set_initial_sash_positions(tries + 1))
            return
        self._editor_sash_set = True
        self._editor_vpane.sashpos(0, round(total * 13 / 30))

    def _on_close(self):
        # Something still changing things on Piwigo?  Killing the process would
        # abandon it half-done, so say so, and if the answer is still yes, ask
        # it to stop at a clean point and give it a moment to do so.
        if self._in_flight:
            running = "\n  ".join(op.description for op in self._in_flight)
            if not messagebox.askyesno(
                    "Still Working on Piwigo",
                    f"This is still running:\n\n  {running}\n\n"
                    "Quitting now would stop it part-way, and photos could be "
                    "left half-moved.\n\nQuit anyway?",
                    icon="warning", parent=self.root):
                return
            for op in list(self._in_flight):
                op.cancel.set()
            self._wait_for_ops_then(self._finish_close)
            return
        self._finish_close()

    def _capture_window_state(self, state: dict, may_unmaximise: bool = False):
        """Record the window's size, position and maximised-ness into state.

        Tk reports a maximised window's geometry as its maximised size, so the
        size to restore to can only be read by un-maximising.  That is fine at
        exit, where the window is about to vanish, and not fine mid-session --
        so away from exit a maximised window keeps whatever restore size was
        already saved rather than overwriting it with the full-screen one.
        """
        zoomed = self._is_zoomed(self.root)
        state["zoomed"] = zoomed
        if zoomed and may_unmaximise:
            self._set_zoomed(False)
            self.root.update_idletasks()
        if not zoomed or may_unmaximise:
            state["geometry"] = self.root.geometry()

    def _wait_for_ops_then(self, done, waited: float = 0.0):
        """Let cancelled operations reach a clean stopping point, then carry on.
        Bounded, so a wedged worker can never leave PE unquittable."""
        if not self._in_flight or waited >= 5.0:
            if self._in_flight:
                logger.warning("Quitting with operations still registered: "
                               f"{[op.description for op in self._in_flight]}")
            done()
            return
        self.set_status("Finishing the current photo before quitting…")
        self.root.after(100, lambda: self._wait_for_ops_then(done, waited + 0.1))

    def _finish_close(self):
        self._save_current_custom_fields()
        if not self._confirm_discard_edits(action="Quit"):
            return
        state: dict = dict(self._state)
        self._capture_window_state(state, may_unmaximise=True)
        state[MODE_KEY] = self._mode
        # The divider, as a fraction so it survives the window being resized.
        # Only Move and Copy Photos' is kept: it is the one whose two halves
        # are both albums, where a lopsided split is worth remembering.
        self._remember_sash()
        frac = self._mode_sash.get(MODE_MOVE)
        if frac is not None:
            try:
                min_frac = self._min_sash_px() / max(self._main_pane.winfo_width(), 1)
                state["sash_frac"] = max(min_frac, min(1.0 - min_frac, frac))
            except Exception:
                pass
        if self.current_album_id is not None:
            state["album_id"]   = self.current_album_id
            state["album_name"] = self.current_album_name
        if self.target_album_id is not None:
            state["target_album_id"]   = self.target_album_id
            state["target_album_name"] = self.target_album_name
        _save_state(state)
        self.root.destroy()

    def _on_ctrl_z(self, _event=None):
        self._undo_drag_drop()

    def _on_f5_refresh(self, _event=None):
        self._load_album_photos()
        if self._two_panel and self.target_album_id is not None:
            self._load_target_album_photos()

    # -----------------------------------------------------------------------
    # The three modes
    # -----------------------------------------------------------------------
    # The strip is one outlined group divided into three, so that it reads as
    # something to click without the boxes and bevels that made the notebook
    # look like a filing cabinet.  The mode you are in is the lit segment, and
    # carries the bar; the other two are flat and grey.
    _TAB_BORDER    = "#c3c8cd"      # around the group, and between segments
    _TAB_FILL      = "#f1f3f5"      # the modes you are not in
    _TAB_FILL_OVER = "#e4e8ec"      # under the pointer
    _TAB_FILL_ON   = "#ffffff"      # the one you are
    _TAB_TEXT      = "#5f6368"
    _TAB_TEXT_OVER = "#202124"
    _TAB_TEXT_ON   = "#1a1a1a"
    _TAB_BAR       = "#1a73e8"      # the bar under the current mode
    _TAB_PAD_X     = 14
    _TAB_PAD_Y     = 5
    _TAB_BAR_PX    = 3

    def _build_mode_tabs(self):
        """The three modes, as a row of tabs.

        Built by hand rather than from a Notebook: its pages would have to be
        empty anyway -- a Tk widget belongs to one parent for life, so real
        pages would mean a second copy of the thumbnail panels -- and a strip
        of labels is both plainer to look at and simpler to reason about.  A
        click asks to change mode and is allowed to be refused, so the strip
        only ever repaints once the change has actually happened.
        """
        bg = ttk.Style().lookup("TFrame", "background") or "SystemButtonFace"
        strip = tk.Frame(self.root, background=bg)
        strip.pack(side="top", fill="x", padx=8)
        # The group's own background is the outline: the segments inside it are
        # laid one pixel apart, so what shows between and around them is a
        # hairline border rather than three separate boxes.
        group = tk.Frame(strip, background=self._TAB_BORDER)
        group.pack(side="left", pady=5)

        self._tab_widgets = {}
        last = _MODES[-1]
        for label in _MODES:
            tab = tk.Frame(group, background=self._TAB_FILL, cursor="hand2")
            tab.pack(side="left", padx=(1, 1 if label == last else 0), pady=1)
            text = tk.Label(tab, text=label, background=self._TAB_FILL,
                            fg=self._TAB_TEXT, cursor="hand2",
                            padx=self._TAB_PAD_X, pady=self._TAB_PAD_Y)
            text.pack(side="top")
            bar = tk.Frame(tab, height=self._TAB_BAR_PX,
                           background=self._TAB_FILL)
            bar.pack(side="top", fill="x")
            for w in (tab, text):
                w.bind("<Button-1>", lambda _e, m=label: self._request_mode(m))
                w.bind("<Enter>",    lambda _e, m=label: self._tab_hover(m, True))
                w.bind("<Leave>",    lambda _e, m=label: self._tab_hover(m, False))
            self._tab_widgets[label] = (tab, text, bar)
        self._paint_tabs()

    def _tab_hover(self, mode: str, over: bool):
        if mode == self._mode:
            return                          # the current one is already lit
        tab, text, bar = self._tab_widgets[mode]
        fill = self._TAB_FILL_OVER if over else self._TAB_FILL
        tab.config(background=fill)
        bar.config(background=fill)
        text.config(background=fill,
                    fg=self._TAB_TEXT_OVER if over else self._TAB_TEXT)

    def _paint_tabs(self):
        """Show which mode is current: the lit segment, with the bar under it."""
        for label, (tab, text, bar) in self._tab_widgets.items():
            on   = label == self._mode
            fill = self._TAB_FILL_ON if on else self._TAB_FILL
            tab.config(background=fill)
            text.config(background=fill,
                        fg=self._TAB_TEXT_ON if on else self._TAB_TEXT)
            bar.config(background=self._TAB_BAR if on else fill)

    def _request_mode(self, mode: str):
        """A tab was clicked.  Nothing moves unless the mode being left agrees
        to be left, and the strip follows the window rather than leading it."""
        if mode == self._mode:
            return
        if not self._may_leave_mode(mode):
            return
        self._show_mode(mode)

    def _select_tab(self, mode: str):
        """Put the strip on a mode.  Called by _show_mode, once it is true."""
        self._paint_tabs()

    def _may_leave_mode(self, going_to: str) -> bool:
        """Whether the mode being left can be left.  Anything typed but not
        uploaded is asked about, and the answer may be no."""
        self._save_current_custom_fields()
        return self._confirm_discard_edits(action=f"Go to {going_to}")

    # What each mode shows, left to right, and how the width is shared out.
    # Every one of these is built once at start-up; a mode change is which two
    # are in the pane.
    _MODE_PANES = {
        MODE_MOVE:   (("source", 2), ("target", 2)),
        MODE_EDIT:   (("source", 2), ("editor", 3)),
        MODE_REVIEW: (("editor", 3), ("record", 2)),
    }
    # Where the divider sits the first time a mode is shown
    _MODE_SASH = {MODE_MOVE: 0.5, MODE_EDIT: 0.4, MODE_REVIEW: 0.6}

    def _pane_widget(self, name: str):
        return {"source": self._source_panel.frame,
                "target": self._target_panel.frame,
                "editor": self._editor_host,
                "record": self._ss_record_host}[name]

    def _show_mode(self, mode: str):
        """Lay the window out for one mode.  The switch is already agreed."""
        if self._mode == MODE_REVIEW and mode != MODE_REVIEW:
            self._exit_ss_review()
        self._remember_sash()
        self._mode = mode
        self._show_panes(mode)
        if mode == MODE_REVIEW:
            self._enter_ss_review()
        self._select_tab(mode)

    def _show_panes(self, mode: str):
        """Put the two widgets this mode wants into the pane, and nothing else.

        Forgetting a pane hides it; it keeps everything it holds -- which is
        what lets one editor serve both the mode that edits a photo and the
        mode that reviews the reports on one.
        """
        # The tree/grid divider inside each thumbnail panel is measured in
        # pixels, so it drifts when the panel's width changes.  Note it before
        # the widths change and put it back once they have settled.
        inner = {}
        for name, panel in (("source", self._source_panel),
                            ("target", self._target_panel)):
            try:
                inner[name] = panel.hpane.sashpos(0)
            except Exception:
                pass
        self._two_panel = mode == MODE_MOVE

        for pane in list(self._main_pane.panes()):
            self._main_pane.forget(pane)
        for name, weight in self._MODE_PANES[mode]:
            self._main_pane.add(self._pane_widget(name), weight=weight)
        if any(n == "editor" for n, _w in self._MODE_PANES[mode]):
            # It has a height to divide now, which it had not at start-up
            self.root.after(60, self._set_initial_sash_positions)

        frac = self._mode_sash.get(mode, self._MODE_SASH[mode])

        def settle(frac=frac, inner=inner, tries=0):
            total = self._main_pane.winfo_width()
            if total < 50:
                if tries < 25:          # the pane has not been given its size yet
                    self.root.after(20, lambda: settle(frac, inner, tries + 1))
                return
            min_frac = self._min_sash_px() / total
            try:
                self._main_pane.sashpos(
                    0, round(total * max(min_frac, min(1.0 - min_frac, frac))))
                self._main_pane.update_idletasks()
            except Exception:
                pass
            for name, pos in inner.items():
                panel = self._source_panel if name == "source" else self._target_panel
                if any(n == name for n, _w in self._MODE_PANES[self._mode]):
                    self._apply_sub_sash(panel.hpane, pos)

        self.root.after(50, settle)

    def _remember_sash(self):
        """Where the divider was left in the mode being leaving, so that coming
        back to it looks the way it was left."""
        try:
            total = self._main_pane.winfo_width()
            if total > 10:
                self._mode_sash[self._mode] = self._main_pane.sashpos(0) / total
        except Exception:
            pass

    # -----------------------------------------------------------------------
    # Status
    # -----------------------------------------------------------------------
    def set_status(self, msg: str):
        self.status_var.set(msg)

    # -----------------------------------------------------------------------
    # Startup album hierarchy refresh
    # -----------------------------------------------------------------------
    def _refresh_hierarchy_on_startup(self):
        """Fetch the album list from Piwigo and save Piwigo AlbumHierarchy.json.
        Runs in a background thread; status bar shows progress."""
        self.set_status("Refreshing album hierarchy…")

        def worker():
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get(
                        "rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                try:
                    n = AlbumHierarchy._fetch_and_save_hierarchy(
                        client, lambda msg: self.root.after(0, lambda m=msg: self.set_status(m)))
                finally:
                    _logout(client)     # a failed refresh must not strand a session
                self.root.after(0, lambda: self.set_status(
                    f"Album hierarchy refreshed ({n} albums)."))
                self.root.after(0, self._populate_source_hierarchy_tree)
                self.root.after(0, self._populate_hierarchy_tree)
            except Exception as e:
                logger.warning(f"Could not refresh album hierarchy: {e}")
                self.root.after(0, lambda e=e: self.set_status(
                    f"Hierarchy refresh failed: {e}"))

        threading.Thread(target=worker, daemon=True).start()

    # -----------------------------------------------------------------------
    # Album selection
    def _on_source_album_selected_from_tree(self, album_id: int, fullname: str):
        if album_id != self.current_album_id:
            self._on_album_selected(album_id, fullname)

    def _on_target_album_selected_from_tree(self, album_id: int, fullname: str):
        if album_id != self.target_album_id:
            self._on_target_album_selected(album_id, fullname)

    def _on_source_context_menu(self, event, iid: int, img_dict: dict, cell):
        menu = tk.Menu(cell, tearoff=0)
        if iid in self._source_panel.selected_ids and len(self._source_panel.selected_ids) > 1:
            n = len(self._source_panel.selected_ids)
            menu.add_command(
                label=f"Remove {n} selected from Album",
                command=lambda: self._remove_selection_from_album('left'))
        else:
            menu.add_command(label="Remove from Album",
                             command=lambda: self._remove_from_album(iid, img_dict, 'left'))
        menu.tk_popup(event.x_root, event.y_root)

    def _on_target_context_menu(self, event, iid: int, img_dict: dict, cell):
        menu = tk.Menu(cell, tearoff=0)
        if iid in self._target_panel.selected_ids and len(self._target_panel.selected_ids) > 1:
            n = len(self._target_panel.selected_ids)
            menu.add_command(
                label=f"Remove {n} selected from Album",
                command=lambda: self._remove_selection_from_album('right'))
        else:
            menu.add_command(label="Remove from Album",
                             command=lambda: self._remove_from_album(iid, img_dict, 'right'))
        menu.tk_popup(event.x_root, event.y_root)

    def _on_album_selected(self, album_id: int, fullname: str):
        self.current_album_id   = album_id
        self.current_album_name = fullname
        self.album_var.set(fullname)
        self.set_status(f"Album selected: {fullname}")
        self._load_album_photos()

    # -----------------------------------------------------------------------
    # Album hierarchy tree population
    # -----------------------------------------------------------------------
    def _populate_panel_hierarchy_tree(self, panel: "ThumbnailPanel",
                                       saved_id_attr: str, saved_name_attr: str,
                                       album_id_attr: str, album_name_attr: str,
                                       album_var: tk.StringVar,
                                       load_fn):
        """Load Piwigo AlbumHierarchy.json into `panel`'s AlbumTreeWidget."""
        try:
            hier_file = AlbumHierarchy._album_hierarchy_file()
            if not hier_file.exists():
                return
            with open(hier_file, encoding="utf-8") as f:
                hierarchy = json.load(f)
        except Exception as e:
            logger.warning(f"Could not load hierarchy for {panel.side} tree: {e}")
            return

        saved_id = getattr(self, saved_id_attr)
        if saved_id is not None:
            # First population: restore previous session album.
            # Set album_id first so the selection event guard in on_tree_select
            # sees album_id == current and does not trigger a premature photo load.
            setattr(self, saved_id_attr, None)
            setattr(self, album_id_attr, int(saved_id))
            panel.atw.populate(hierarchy, select_id=int(saved_id))
            iid = str(saved_id)
            if panel.tree.exists(iid):
                fullname = panel.tree_fullname_by_iid.get(
                    iid, getattr(self, saved_name_attr) or "")
                setattr(self, album_name_attr, fullname)
                album_var.set(fullname or "(none)")
                self.root.after(0, load_fn)
            return

        # Subsequent refreshes: re-select whatever is currently active.
        current_id = getattr(self, album_id_attr)
        panel.atw.populate(hierarchy, select_id=current_id)

    def _populate_source_hierarchy_tree(self):
        """Load Piwigo AlbumHierarchy.json into the source (left) embedded tree."""
        self._populate_panel_hierarchy_tree(
            self._source_panel,
            saved_id_attr   = '_saved_album_id',
            saved_name_attr = '_saved_album_name',
            album_id_attr   = 'current_album_id',
            album_name_attr = 'current_album_name',
            album_var       = self.album_var,
            load_fn         = self._load_album_photos,
        )

    def _populate_hierarchy_tree(self):
        """Load Piwigo AlbumHierarchy.json into the target (right) embedded tree."""
        self._populate_panel_hierarchy_tree(
            self._target_panel,
            saved_id_attr   = '_saved_target_album_id',
            saved_name_attr = '_saved_target_album_name',
            album_id_attr   = 'target_album_id',
            album_name_attr = 'target_album_name',
            album_var       = self.target_album_var,
            load_fn         = self._load_target_album_photos,
        )

    def _on_target_album_selected(self, album_id: int, fullname: str):
        self.target_album_id   = album_id
        self.target_album_name = fullname
        self.target_album_var.set(fullname)
        self.set_status(f"Target album selected: {fullname}")
        self._load_target_album_photos()

    # -----------------------------------------------------------------------
    # Progress dialog helper
    # -----------------------------------------------------------------------
    # ── Operations that change things on Piwigo ──────────────────────────────
    def _begin_server_op(self, description: str) -> "_ServerOp":
        """Register an operation for the duration of its work.  Always pair with
        _end_server_op in a finally, or exit will warn about a phantom."""
        op = _ServerOp(description)
        self._in_flight.append(op)      # list ops are atomic enough under the GIL
        return op

    def _end_server_op(self, op: "_ServerOp"):
        try:
            self._in_flight.remove(op)
        except ValueError:
            pass

    def _make_progress_dialog(self, title: str, heading: str, total: int,
                               subheading: str = "",
                               initial_stage: str = "Starting…",
                               grab: bool = False,
                               on_cancel=None):
        """Create a centered, non-closeable progress dialog.

        total > 0  → determinate bar (0..total)
        total == 0 → indeterminate (spinning) bar

        Returns (set_stage, advance, close_dlg) — all thread-safe via root.after.
          set_stage(msg)  update the stage label
          advance(n)      set progress bar value
          close_dlg()     stop the bar and destroy the dialog
        """
        dlg = tk.Toplevel(self.root)
        dlg.title(title)
        dlg.resizable(False, False)
        if grab:
            dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", lambda: None)
        dlg_alive = [True]
        dlg.bind("<Destroy>", lambda _e: dlg_alive.__setitem__(0, False))

        ttk.Label(dlg, text=heading, padding=(16, 12, 16, 2)).pack()
        if subheading:
            ttk.Label(dlg, text=subheading, padding=(16, 0, 16, 8)).pack()
        if total > 0:
            pbar = ttk.Progressbar(dlg, mode="determinate",
                                   maximum=total, length=380)
        else:
            pbar = ttk.Progressbar(dlg, mode="indeterminate", length=380)
        pbar.pack(padx=16, pady=(0, 4))
        if total == 0:
            pbar.start(12)
        stage_var = tk.StringVar(value=initial_stage)
        ttk.Label(dlg, textvariable=stage_var, foreground="gray",
                  padding=(16, 0, 16, 12)).pack()

        if on_cancel is not None:
            def _cancel():
                cancel_btn.config(state="disabled")
                stage_var.set("Stopping after the current photo…")
                on_cancel()
            cancel_btn = ttk.Button(dlg, text="Cancel", command=_cancel)
            cancel_btn.pack(pady=(0, 12))
            dlg.protocol("WM_DELETE_WINDOW", _cancel)   # the X means cancel now

        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        dlg.geometry(f"{dw}x{dh}+{rx+(rw-dw)//2}+{ry+(rh-dh)//2}")

        def set_stage(msg):
            self.root.after(0, lambda: stage_var.set(msg) if dlg_alive[0] else None)

        def advance(n):
            self.root.after(0, lambda: pbar.__setitem__("value", n) if dlg_alive[0] else None)

        def close_dlg():
            self.root.after(0, lambda: (pbar.stop(), dlg.destroy())
                            if dlg_alive[0] else None)

        return set_stage, advance, close_dlg

    # -----------------------------------------------------------------------
    # Load & display thumbnails
    # -----------------------------------------------------------------------
    def _load_panel_photos(self, panel: "ThumbnailPanel",
                           album_id: int, album_name: str,
                           count_var: tk.StringVar):
        # Cancel any in-flight load for this panel: increment generation and
        # close the old progress dialog so the old worker stops adding cells.
        panel.load_gen += 1
        gen = panel.load_gen
        if panel._load_dlg is not None:
            try:
                panel._load_dlg.destroy()
            except Exception:
                pass
            panel._load_dlg = None

        panel.loading_album_id = album_id
        panel.clear()
        self._drag_batch.clear()
        count_var.set("")
        self.set_status(f"Fetching photos from \"{album_name}\"…")

        dlg = tk.Toplevel(self.root)
        panel._load_dlg = dlg
        dlg.title("Downloading Photos")
        dlg.resizable(False, False)
        dlg_alive = [True]
        dlg.bind("<Destroy>", lambda _e: dlg_alive.__setitem__(0, False))

        ttk.Label(dlg, text="Downloading thumbnails from:",
                  padding=(16, 12, 16, 2)).pack()
        ttk.Label(dlg, text=album_name,
                  font=("TkDefaultFont", 9, "bold"),
                  padding=(16, 0, 16, 8)).pack()
        pbar = ttk.Progressbar(dlg, mode="indeterminate", length=360)
        pbar.pack(padx=16, pady=(0, 4))
        pbar.start(12)
        count_lbl_var = tk.StringVar(value="Connecting…")
        ttk.Label(dlg, textvariable=count_lbl_var, foreground="gray",
                  padding=(16, 0, 16, 4)).pack()

        def _cancel_load():
            """Stop loading this album.  Bumping the generation is all it takes:
            the worker checks it before every thumbnail and returns, leaving the
            panel showing however many arrived."""
            cancel_btn.config(state="disabled")
            count_lbl_var.set("Stopping…")
            panel.load_gen += 1
            panel.loading_album_id = None
            panel._load_dlg = None
            if dlg_alive[0]:
                dlg.destroy()
            shown = len(panel.thumb_cells)
            self.set_status(
                f'Stopped loading "{album_name}" — {shown} '
                f'photo{"s" if shown != 1 else ""} shown.')

        cancel_btn = ttk.Button(dlg, text="Cancel", command=_cancel_load)
        cancel_btn.pack(pady=(0, 12))
        dlg.protocol("WM_DELETE_WINDOW", _cancel_load)   # the X cancels too

        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(),  self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(),  self.root.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(),     dlg.winfo_reqheight()
        dlg.geometry(f"{dw}x{dh}+{rx+(rw-dw)//2}+{ry+(rh-dh)//2}")

        def _on_total(n):
            def _apply():
                if not dlg_alive[0]: return
                pbar.stop()
                pbar.configure(mode="determinate", maximum=max(n, 1))
                count_lbl_var.set(f"0 / {n}")
            self.root.after(0, _apply)

        def _on_progress(done, total):
            def _apply():
                if not dlg_alive[0]: return
                pbar["value"] = done
                count_lbl_var.set(f"{done} / {total}")
            self.root.after(0, _apply)

        def _on_done():
            def _apply():
                panel._load_dlg = None
                if panel.load_gen == gen:
                    panel.loading_album_id = None
                if dlg_alive[0]:
                    dlg.destroy()
            self.root.after(0, _apply)

        threading.Thread(
            target=self._worker_fetch_photos,
            args=(panel, album_id, album_name, count_var, _on_total, _on_progress, _on_done, gen),
            daemon=True).start()

    def _load_album_photos(self):
        if self.current_album_id is None:
            messagebox.showinfo("No Album", "Please select an album first.")
            return
        self._load_panel_photos(self._source_panel,
                                self.current_album_id, self.current_album_name,
                                self.thumb_count_var)

    def _load_target_album_photos(self):
        if self.target_album_id is None:
            return
        self._load_panel_photos(self._target_panel,
                                self.target_album_id, self.target_album_name,
                                self.target_thumb_count_var)

    def _worker_fetch_photos(self, panel: "ThumbnailPanel",
                             album_id: int, album_name: str,
                             count_var: tk.StringVar,
                             on_total, on_progress, on_done, gen: int):
        try:
            creds  = _store.load_credentials()
            params = _store.load_op_params()
            client = AlbumHierarchy.PiwigoClient(
                creds["url"], creds["username"], creds["password"],
                verify_ssl=creds.get("verify_ssl", True),
                rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
            client.login(creds["username"], creds["password"])
            try:
                images = client.get_album_images(album_id)
            finally:
                _logout(client)   # thumbnails are fetched below without a session

            if gen != panel.load_gen:
                return
            panel.album_images = images
            panel.shown_album_id = album_id
            n = len(images)
            self.root.after(0, lambda: count_var.set(f"{n} photo{'s' if n != 1 else ''}"))
            on_total(n)

            verify = creds.get("verify_ssl", True)
            for idx, img_dict in enumerate(images):
                if gen != panel.load_gen:
                    return
                self._worker_download_thumb(panel, img_dict, verify, gen)
                on_progress(idx + 1, n)

            if gen != panel.load_gen:
                return
            on_done()
            self.root.after(0, lambda: self.set_status(
                f"Loaded {n} photo{'s' if n != 1 else ''} from \"{album_name}\""))
        except Exception as e:
            logger.exception("Error fetching photos")
            on_done()
            self.root.after(0, lambda e=e: messagebox.showerror("Error", str(e)))
            self.root.after(0, lambda e=e: self.set_status(f"Error: {e}"))

    def _worker_download_thumb(self, panel: "ThumbnailPanel", img_dict: dict,
                               verify: bool, gen: int):
        if not PIL_AVAILABLE or not REQUESTS_AVAILABLE:
            return
        image_id = img_dict.get("id")
        url = _pick_derivative_url(
            img_dict,
            ("thumb", "square", "small", "2small", "xsmall", "medium", "large"))
        if not url:
            url = img_dict.get("element_url", "")
        if not url:
            logger.warning(f"Image {image_id}: no URL found. "
                           f"derivatives={list(img_dict.get('derivatives', {}).keys())}")
            return
        try:
            with warnings.catch_warnings():
                if not verify:
                    warnings.simplefilter("ignore", urllib3.exceptions.InsecureRequestWarning)
                resp = requests.get(url, verify=verify, timeout=15)
                resp.raise_for_status()
            pil = Image.open(BytesIO(resp.content))
            pil.load()
            if pil.mode not in ("RGB", "RGBA"):
                pil = pil.convert("RGB")
            pil.thumbnail(self._thumb_size, Image.Resampling.LANCZOS)
            if gen != panel.load_gen:
                return
            def _schedule(iid=image_id, d=img_dict, p=pil):
                if gen == panel.load_gen:
                    panel.thumb_cache[iid] = p
                    panel.add_cell(iid, d)
            self.root.after(0, _schedule)
        except Exception as e:
            logger.warning(f"Thumbnail {image_id} ({url}): {e}")

    # -----------------------------------------------------------------------
    # Download Album  (RMB menu on either album hierarchy tree)
    # -----------------------------------------------------------------------
    _DL_DEFAULT_SECS_PER_PHOTO = 10.0   # starting estimate until real timings exist

    def _extend_album_tree_menu(self, atw, menu: tk.Menu, album_id: int, node: dict):
        # If the clicked row is part of a multi-selection, offer to download all
        # the selected albums; otherwise just the clicked one.
        sel = atw.tree.selection()
        if str(album_id) in sel and len(sel) > 1:
            nodes = [atw._node_by_iid[s] for s in sel if s in atw._node_by_iid]
            label = f"Download {len(nodes)} Albums"
            needs_label = f"Download Need_IDs from {len(nodes)} Albums"
        else:
            nodes = [node]
            label = "Download Album"
            needs_label = "Download Need_IDs from Album"
        menu.add_separator()
        menu.add_command(
            label=label,
            command=lambda: self.root.after(50, lambda: self._download_album(nodes)))
        menu.add_command(
            label=needs_label,
            command=lambda: self.root.after(
                50, lambda: self._download_album(nodes, needs_id_only=True)))

    def _download_album(self, nodes: list[dict], needs_id_only: bool = False):
        """RMB 'Download Album' / 'Download Need_IDs from Album': confirm scope,
        pick destination, estimate, confirm, go.  With needs_id_only the albums are
        walked exactly as usual but only photos tagged Needs-ID are fetched."""
        title = "Download Need_IDs" if needs_id_only else "Download Album"
        include_subs = False
        if any(n.get("children") for n in nodes):
            what = (f'"{nodes[0]["name"]}" has sub-albums.' if len(nodes) == 1 else
                    "One or more of the selected albums have sub-albums.")
            ans = messagebox.askyesnocancel(
                title,
                f"{what}\n\nDownload the sub-albums as well?",
                parent=self.root)
            if ans is None:
                return
            include_subs = ans

        if include_subs and len(nodes) > 1:
            # Drop albums nested inside another selected album's subtree --
            # they will be downloaded as part of that album anyway.
            def ids_under(n: dict) -> set:
                out = set()
                for ch in n.get("children", []):
                    out.add(ch["id"])
                    out |= ids_under(ch)
                return out
            covered: set = set()
            for n in nodes:
                covered |= ids_under(n)
            nodes = [n for n in nodes if n["id"] not in covered]

        dest = filedialog.askdirectory(
            parent=self.root, mustexist=True,
            title="Select the directory to download the album"
                  + ("s" if len(nodes) > 1 else "") + " into")
        if not dest:
            return
        dest_dir = Path(dest)

        # Mirror each album's position in the hierarchy: album A inside album B
        # downloads into <dest>/B/A (fullname is the " / "-separated breadcrumb).
        def node_root(n: dict) -> Path:
            p = dest_dir
            for part in n.get("fullname", n["name"]).split(" / "):
                p = p / _sanitize_filename(part)
            return p
        roots = [(n, node_root(n)) for n in nodes]
        dest_display = roots[0][1] if len(nodes) == 1 else dest_dir

        count_key = "total_nb_images" if include_subs else "nb_images"
        n_photos  = sum(n.get(count_key, 0) for n in nodes)
        if n_photos == 0:
            what = (f'"{nodes[0]["name"]}" contains' if len(nodes) == 1 else
                    "The selected albums contain")
            messagebox.showinfo(title, f"{what} no photos.", parent=self.root)
            return

        names = [n.get("fullname", n["name"]) for n in nodes]
        if len(names) == 1:
            src_txt = f"Source album:  {names[0]}"
        else:
            shown = names[:6] + ([f"…and {len(names) - 6} more"] if len(names) > 6 else [])
            src_txt = "Source albums:\n  " + "\n  ".join(shown)

        times = self._state.get("download_secs_per_photo") or []
        secs_per = sum(times) / len(times) if times else self._DL_DEFAULT_SECS_PER_PHOTO
        subs_note = " (including sub-albums)" if include_subs else ""
        # Which of those photos carry the tag is only known once the image lists
        # have been fetched, so the count and the estimate are upper bounds here.
        if needs_id_only:
            photos_txt = (f"Photos:  up to {n_photos:,}{subs_note}, only those\n"
                          f'          tagged "Needs-ID" or with "??" in the caption')
            time_txt   = f"Estimated time:  up to {_format_duration(secs_per * n_photos)}"
        else:
            photos_txt = f"Photos:  {n_photos:,}{subs_note}"
            time_txt   = f"Estimated time:  {_format_duration(secs_per * n_photos)}"
        if not messagebox.askyesno(
                "Begin Download?",
                f"{src_txt}\n"
                f"{photos_txt}\n"
                f"{time_txt}\n"
                f"Destination:  {dest_display}\n\n"
                "Begin the download?",
                parent=self.root):
            return

        self._run_album_download(roots, include_subs, dest_display, needs_id_only)

    def _run_album_download(self, roots: list[tuple[dict, Path]],
                            include_subs: bool, dest_display: Path,
                            needs_id_only: bool = False):
        """Progress dialog + background worker for an album download.

        roots holds (album_node, destination_dir) for each top-level album;
        dest_display is the path shown in the completion dialog."""
        title = "Download Need_IDs" if needs_id_only else "Download Album"
        dlg = tk.Toplevel(self.root)
        dlg.title("Downloading Need_IDs" if needs_id_only else "Downloading Album")
        dlg.resizable(False, False)
        dlg.grab_set()
        # The download's own cancel and the one exit uses are the same signal
        sop = self._begin_server_op(
            "Downloading photos" if not needs_id_only else "Downloading Need_IDs")
        cancel_evt = sop.cancel

        action_var = tk.StringVar(value="Fetching image lists…")
        count_var  = tk.StringVar(value="")
        ttk.Label(dlg, textvariable=action_var, width=60, anchor='w',
                  padding=(16, 12, 16, 4)).pack()
        bar = ttk.Progressbar(dlg, mode="determinate", length=380, maximum=1, value=0)
        bar.pack(padx=16, pady=(0, 4))
        ttk.Label(dlg, textvariable=count_var, padding=(16, 0, 16, 4)).pack()

        def _cancel():
            cancel_evt.set()
            action_var.set("Cancelling…")
            cancel_btn.config(state="disabled")
        cancel_btn = ttk.Button(dlg, text="Cancel", command=_cancel)
        cancel_btn.pack(pady=(0, 12))
        dlg.protocol("WM_DELETE_WINDOW", _cancel)

        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        dlg.geometry(f"+{rx + (rw - dlg.winfo_reqwidth()) // 2}"
                     f"+{ry + (rh - dlg.winfo_reqheight()) // 2}")

        def progress(done: int, total: int, name: str):
            def _apply():
                if dlg.winfo_exists() and not cancel_evt.is_set():
                    bar.config(maximum=max(total, 1), value=done)
                    action_var.set(_truncate(name, 60))
                    count_var.set(f"{done:,} of {total:,}")
            self.root.after(0, _apply)

        def finish(downloaded: int, skipped: int, errors: int, dl_secs: float,
                   cancelled: bool, err_msg: str):
            if dlg.winfo_exists():
                dlg.destroy()
            if err_msg:
                messagebox.showerror(title, err_msg, parent=self.root)
                self.set_status(f"Album download failed: {err_msg}")
                return
            if not (downloaded or skipped or errors) and not cancelled:
                msg = ('No photos tagged "Needs-ID" or with "??" in the caption '
                       "were found." if needs_id_only
                       else "No photos were found to download.")
                self.set_status(msg)
                messagebox.showinfo(title, msg, parent=self.root)
                return
            if downloaded:
                # Rolling per-photo average over the last ten downloads;
                # persisted via self._state when the app closes.
                times = list(self._state.get("download_secs_per_photo") or [])
                times.append(round(dl_secs / downloaded, 2))
                self._state["download_secs_per_photo"] = times[-10:]
            bits = [f"downloaded {downloaded:,}"]
            if skipped:
                bits.append(f"skipped {skipped:,} already present")
            if errors:
                bits.append(f"{errors:,} errors (see log)")
            summary = (("Download cancelled: " if cancelled else "Download complete: ")
                       + ", ".join(bits) + ".")
            self.set_status(summary)
            (messagebox.showwarning if errors else messagebox.showinfo)(
                title, f"{summary}\n\nDestination:\n{dest_display}",
                parent=self.root)

        def run():
            try:
                self._worker_download_album(roots, include_subs, cancel_evt,
                                            progress, finish, needs_id_only)
            finally:
                self._end_server_op(sop)

        threading.Thread(target=run, daemon=True).start()

    def _worker_download_album(self, roots: list[tuple[dict, Path]], include_subs: bool,
                               cancel_evt: threading.Event, progress, finish,
                               needs_id_only: bool = False):
        downloaded = skipped = errors = 0
        dl_secs = 0.0
        try:
            creds  = _store.load_credentials()
            params = _store.load_op_params()
            verify = creds.get("verify_ssl", True)
            client = AlbumHierarchy.PiwigoClient(
                creds["url"], creds["username"], creds["password"],
                verify_ssl=verify,
                rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
            client.login(creds["username"], creds["password"])
            try:
                # Enumerate the albums to download, each with its destination directory
                # (nested to mirror the album hierarchy).
                jobs: list[tuple[dict, Path]] = []

                def walk(n: dict, dir_: Path):
                    jobs.append((n, dir_))
                    if include_subs:
                        for ch in n.get("children", []):
                            walk(ch, dir_ / _sanitize_filename(ch["name"]))
                for nd, root_dir in roots:
                    walk(nd, root_dir)

                # An album's image list carries no tags, so the ids of the
                # Needs-ID photos are fetched once and intersected below.
                needs_ids: set = set()
                if needs_id_only:
                    for t in client.get_tags():
                        if _is_needs_id_tag_name(t.get("name", "")):
                            needs_ids |= client.get_tag_image_ids(int(t["id"]))
                    logger.info(f"Needs-ID tag covers {len(needs_ids)} photos")

                album_lists: list[tuple[Path, list]] = []
                total = 0
                for n_, dir_ in jobs:
                    if cancel_evt.is_set():
                        break
                    imgs = client.get_album_images(n_["id"])
                    if needs_id_only:
                        imgs = [i for i in imgs if _needs_identification(i, needs_ids)]
                        if not imgs:
                            continue    # no folder for an album with nothing to fetch
                    album_lists.append((dir_, imgs))
                    total += len(imgs)

                done = 0
                for dir_, imgs in album_lists:
                    if cancel_evt.is_set():
                        break
                    dir_.mkdir(parents=True, exist_ok=True)
                    used: set[str] = set()
                    for img in imgs:
                        if cancel_evt.is_set():
                            break
                        done += 1
                        fname = _photo_filename(img)
                        stem, ext = os.path.splitext(fname)
                        n = 2
                        while fname.lower() in used:
                            fname = f"{stem} ({n}){ext}"
                            n += 1
                        used.add(fname.lower())
                        img_path = dir_ / fname
                        if img_path.exists():
                            skipped += 1
                            progress(done, total, f"Skipping {fname}")
                            continue
                        progress(done, total, fname)
                        try:
                            t0   = time.monotonic()
                            info = client.get_image_info(int(img["id"]))
                            url  = (info.get("element_url") or info.get("high_url")
                                    or _pick_derivative_url(info, ("xxlarge", "xlarge", "large")))
                            if not url:
                                raise RuntimeError("no download URL in image info")
                            with warnings.catch_warnings():
                                if not verify:
                                    warnings.simplefilter(
                                        "ignore", urllib3.exceptions.InsecureRequestWarning)
                                r = client.session.get(url, timeout=60)
                            r.raise_for_status()
                            img_path.write_bytes(r.content)
                            _write_photo_xml(img_path.with_suffix(".xml"), info)
                            img_path.with_suffix(".txt").write_text(
                                str(info.get("comment") or ""), encoding="utf-8")
                            dl_secs    += time.monotonic() - t0
                            downloaded += 1
                        except Exception as e:
                            errors += 1
                            logger.warning(
                                f"Download of image {img.get('id')} ({fname}) failed: {e}")
            finally:
                _logout(client)
            self.root.after(0, lambda: finish(downloaded, skipped, errors, dl_secs,
                                              cancel_evt.is_set(), ""))
        except Exception as e:
            logger.exception("Album download failed")
            self.root.after(0, lambda e=e: finish(downloaded, skipped, errors, dl_secs,
                                                  cancel_evt.is_set(), str(e)))

    # -----------------------------------------------------------------------
    # Review SS Comments  (split screen: embedded editor | SlideShow record)
    # -----------------------------------------------------------------------
    def _enter_ss_review(self):
        """Show the Review tab.

        It always opens, even with nothing to review: a tab that refused to
        appear would leave the strip pointing at a mode the window is not in.
        Where to read comes from the settings and is not asked for here -- an
        empty queue says where it looked and to change it in Settings.
        """
        # Remembered, because the reports being reviewed are the ones these
        # logs held: marking them done must go back to where they came from
        # even if the setting is changed while the review is open.
        self._ss_source = _ss_review_source()
        records = _collect_ss_records(self._ss_source)

        # All the reports on one photo are reviewed together, so work by photo
        self._ss_groups      = _ss_group_by_photo(records)
        self._ss_group_index = 0
        # The photo on screen is whatever the mode before this was looking at;
        # the review is about to put its own there.
        self._clear_editor()

        if self._ss_groups:
            self._show_ss_photo()
        else:
            self._ss_show_empty()

    def _ss_show_empty(self):
        """Nothing to review: say so, and where it looked.

        The queue being empty is the ordinary end of a review as well as the
        state of a wrongly-set folder, so this has to read as both.
        """
        self._ss_album_var.set("")
        self._ss_count_var.set("No photos in the queue")
        self._ss_build_matrix([], [])
        where = _ss_source_label(self._ss_source) or "nowhere yet"
        # _ss_photo_unavailable sets the status line from what it is given
        self._ss_photo_unavailable(
            "Nothing to review",
            f"No unreviewed SlideShow reports were found in\n{where}.",
            "Settings… is where to say which folder, or which files, to read.")

    def _exit_ss_review(self):
        """Leave the Review tab.  Anything unsaved has already been asked
        about by the guard on the tab switch."""
        self._ss_load_gen += 1              # invalidate any in-flight record load
        self._ss_face_hl_ids = []
        self._ss_set_busy(False)
        self._ss_source = ""
        # Let go of the reports: the panel stays, but what is in it belonged to
        # a review that is over, and the face pictures are the larger part of
        # what this mode holds on to.
        self._ss_groups = []
        self._ss_face_thumbs = {}
        self._ss_build_matrix([], [])
        self._ss_count_var.set("")
        self._ss_album_var.set("")
        # The photo itself stays loaded: it is the same editor either way, and
        # Edit Photos can carry straight on with it.

    # True if it is OK to leave the current record (asking about unsaved edits)
    def _ss_confirm_discard(self) -> bool:
        self._save_current_custom_fields()
        return self._confirm_discard_edits()

    def _build_ss_record_panel(self, parent: ttk.LabelFrame):
        """The reports on one photo, side by side: a row per detected face, a
        column per report, and each report's name for that face where they meet."""
        # Everything the SS user typed is shown bold red; labels and anything SS
        # derived for itself (times, album path, file names) stay plain.
        bold = tkfont.nametofont("TkDefaultFont").copy()
        bold.configure(weight="bold")
        self._ss_bold_font = bold

        album_row = ttk.Frame(parent)
        album_row.pack(fill="x")
        ttk.Label(album_row, text="Album:").pack(side="left", padx=(0, 6))
        self._ss_album_var = tk.StringVar()
        ttk.Label(album_row, textvariable=self._ss_album_var, wraplength=460,
                  anchor="w", justify="left").pack(side="left")

        self._ss_count_var = tk.StringVar()
        ttk.Label(parent, textvariable=self._ss_count_var,
                  font=("TkDefaultFont", 9, "italic")).pack(anchor="w", pady=(2, 0))

        bg = ttk.Style().lookup("TFrame", "background") or "SystemButtonFace"
        self._ss_faces_bg = bg
        # PIL can't parse Tk system color names like "SystemButtonFace" --
        # convert once to an RGB tuple for the thumbnail compositing
        r16, g16, b16 = parent.winfo_rgb(bg)
        self._ss_faces_bg_rgb = (r16 // 256, g16 // 256, b16 // 256)

        # The matrix scrolls both ways: down when a photo has more faces than
        # fit, across when it has more reports than fit.  Who each column
        # belongs to, and its ✕, are in a second canvas above the first, which
        # scrolls sideways with it but never vertically -- a heading is no use
        # once it has scrolled off the top of its own rows.
        holder = ttk.Frame(parent)
        holder.pack(fill="both", expand=True, pady=(8, 0))
        header = tk.Canvas(holder, highlightthickness=0, bg=bg)
        canvas = tk.Canvas(holder, highlightthickness=0, bg=bg)
        vscroll = ttk.Scrollbar(holder, orient="vertical", command=canvas.yview)

        def scroll_both(*args):
            canvas.xview(*args)
            header.xview(*args)

        hscroll = ttk.Scrollbar(holder, orient="horizontal", command=scroll_both)
        canvas.configure(yscrollcommand=vscroll.set, xscrollcommand=hscroll.set)
        header.grid(row=0, column=0, sticky="ew")
        canvas.grid(row=1, column=0, sticky="nsew")
        vscroll.grid(row=1, column=1, sticky="ns")
        hscroll.grid(row=2, column=0, sticky="ew")
        holder.rowconfigure(1, weight=1)
        holder.columnconfigure(0, weight=1)
        header_frame = tk.Frame(header, bg=bg)
        header.create_window((0, 0), window=header_frame, anchor="nw")
        inner = tk.Frame(canvas, bg=bg)
        canvas.create_window((0, 0), window=inner, anchor="nw")

        def wheel(event):
            canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")

        # Over the heading as well, so the rows still move when the pointer
        # happens to be resting on it
        for widget in (canvas, header):
            widget.bind("<Enter>",
                        lambda e, w=widget: w.bind_all("<MouseWheel>", wheel))
            widget.bind("<Leave>", lambda e, w=widget: w.unbind_all("<MouseWheel>"))
            widget.bind("<Button-1>", self._ss_collapse_cell, add="+")
        self._ss_matrix_canvas = canvas
        self._ss_matrix_frame  = inner
        self._ss_header_canvas = header
        self._ss_header_frame  = header_frame
        self._ss_hscroll       = hscroll
        # However the contents change size -- and they change a great deal when
        # the face pictures replace their placeholders -- the scrollbars are
        # told again
        inner.bind("<Configure>", self._ss_sync_scrollregion, add="+")
        header_frame.bind("<Configure>", self._ss_sync_scrollregion, add="+")
        canvas.bind("<Configure>", self._ss_sync_scrollregion, add="+")
        # Clicking the empty part of the matrix is "somewhere else" too: those
        # take no focus, so the cell would otherwise stay open
        inner.bind("<Button-1>", self._ss_collapse_cell, add="+")
        header_frame.bind("<Button-1>", self._ss_collapse_cell, add="+")

        nav = ttk.Frame(parent)
        nav.pack(pady=10)
        self._ss_prev_btn = ttk.Button(nav, text="◀ Prev photo",
                                       command=lambda: self._ss_step(-1))
        self._ss_next_btn = ttk.Button(nav, text="Next photo ▶",
                                       command=lambda: self._ss_step(+1))
        self._ss_reject_btn = ttk.Button(nav, text="Reject",
                                         command=self._ss_reject_reports)
        self._ss_prev_btn.pack(side="left", padx=4)
        self._ss_next_btn.pack(side="left", padx=4)
        self._ss_reject_btn.pack(side="left", padx=(16, 4))

    # ── The face-row / report-column matrix ──────────────────────────────────
    _SS_COL_WIDTH   = 22        # characters; a name is rarely longer
    _SS_COMMENT_MAX = 6         # lines of comment before the font starts shrinking

    def _ss_build_matrix(self, rows: list, columns: list):
        """Lay out the current photo's faces against its reports."""
        bg = self._ss_faces_bg
        for frame in (self._ss_matrix_frame, self._ss_header_frame):
            for w in frame.winfo_children():
                w.destroy()
        self._ss_face_labels = []       # one per face row, filled in by the worker
        self._ss_expanded    = None     # the cells are about to be destroyed
        self._ss_row_cells   = []       # the widgets of each row, for the hover tint
        self._ss_cell_vars   = []       # the name cells' variables, kept alive
        self._ss_hover       = None     # the row rebuilt out from under any hover

        grid = self._ss_matrix_frame            # the rows, which scroll
        top  = self._ss_header_frame            # the headings, which do not
        HEAD, COMMENT, FIRST = 0, 1, 0  # two rows in the heading, then the faces

        for c, col in enumerate(columns, start=1):
            head = tk.Frame(top, bg=bg)
            # Left-aligned, so the ✕ sits beside the heading instead of being
            # pushed out to the far edge of the column
            head.grid(row=HEAD, column=c, sticky="w", padx=(10, 0))
            tk.Label(head, text=_ss_column_heading(col), bg=bg,
                     font=("TkDefaultFont", 9, "bold"),
                     fg=_SS_USER_TEXT_FG if col["editor"] else "gray",
                     anchor="w").pack(side="left")
            # Dismissing one report: mark it done and let the rest close up.
            # A Label rather than a Button: a Button's own chrome cannot be
            # trimmed below about 23x21, and the box wanted here is 16x16 --
            # the same ✕ in a quarter less room.
            x_box = tk.Label(head, text="✕", bg=bg, relief="solid", bd=1,
                             padx=1, pady=0, highlightthickness=0,
                             cursor="hand2", font=("TkDefaultFont", 8))
            x_box.pack(side="left", padx=(5, 0))
            x_box.bind("<Button-1>",
                       lambda e, cc=col: self._ss_dismiss_column(cc))
            _Tooltip(lambda: "Done with this report: mark it reviewed in the "
                             "SlideShow log\nand close its column.  The other "
                             "reports on this photo stay.").attach(x_box)

            comment = col["comment"]
            if comment:
                # A long comment gets a smaller font rather than a taller row.
                # A Text rather than a Message so it can be selected and copied
                # -- it is the reviewer's words, and often wanted verbatim.
                lines = 1 + len(comment) // self._SS_COL_WIDTH
                size  = 9 if lines <= self._SS_COMMENT_MAX else (
                        8 if lines <= self._SS_COMMENT_MAX * 2 else 7)
                box = tk.Text(top, bg=bg, fg=_SS_USER_TEXT_FG,
                              font=("TkDefaultFont", size), wrap="word",
                              width=self._SS_COL_WIDTH, height=min(lines, 12),
                              relief="flat", bd=0, highlightthickness=0,
                              cursor="xterm", padx=0, pady=0)
                box.insert("1.0", comment)
                box.configure(state="disabled")     # readable, selectable, not editable
                box.bind("<Control-a>", self._ss_select_all)
                box.bind("<Control-A>", self._ss_select_all)
                box.grid(row=COMMENT, column=c, sticky="new", padx=(10, 0))

        if not columns:
            tk.Label(top, text="(no identifications in these reports)",
                     bg=bg, fg="gray").grid(row=HEAD, column=1, padx=(10, 0),
                                            sticky="w")

        for r, face in enumerate(rows):
            row = FIRST + r
            cells = []
            number_lbl = tk.Label(grid, text=f"#{face['number']}", bg=bg,
                                  font=("TkDefaultFont", 10))
            number_lbl.grid(row=row, column=0, sticky="e", padx=(0, 6))
            cells.append(number_lbl)
            thumb_lbl = tk.Label(grid, text="…", bg=bg, width=9, fg="gray")
            thumb_lbl.grid(row=row, column=0, sticky="w", padx=(26, 10), pady=3)
            cells.append(thumb_lbl)
            # Hovering a thumbnail rings that face on the photo and lights up
            # the row it came from -- and hovering the face on the photo does
            # the same, through the same call
            thumb_lbl.bind("<Enter>", lambda e, i=r: self._ss_set_hover(i))
            thumb_lbl.bind("<Leave>", lambda e: self._ss_set_hover(None))
            self._ss_face_labels.append(thumb_lbl)
            self._ss_show_thumb(thumb_lbl, face["key"])

            for c, col in enumerate(columns, start=1):
                name = col["names"].get(face["key"], "")
                if name:
                    # A read-only Entry rather than a Label, so the name can be
                    # selected and copied into the editor beside it.  Flat and
                    # borderless, so it still reads as a piece of the table.
                    var = tk.StringVar(value=name)
                    self._ss_cell_vars.append(var)      # keep it alive
                    # bg as well as readonlybackground: only the second shows
                    # while it is read-only, but leaving the first at its
                    # default would make the cell inconsistent with the row
                    cell = tk.Entry(grid, textvariable=var, state="readonly",
                                    bg=bg, readonlybackground=bg,
                                    fg=_SS_USER_TEXT_FG,
                                    font=("TkDefaultFont", 11, "bold"),
                                    relief="flat", bd=0, highlightthickness=0,
                                    width=self._SS_COL_WIDTH, cursor="xterm")
                    cell.bind("<Control-a>", self._ss_select_all)
                    cell.bind("<Control-A>", self._ss_select_all)
                    # Clicking it boxes it and opens it out to the right;
                    # clicking anything else puts it back
                    cell.bind("<FocusIn>", lambda e, w=cell: self._ss_expand_cell(w))
                    cell.bind("<FocusOut>", self._ss_collapse_cell)
                    # A name wider than the column is all still in there; the
                    # tooltip is so it can be read without selecting it first
                    _Tooltip(lambda w=cell, t=name:
                             self._ss_hidden_text(w, t)).attach(cell)
                else:
                    cell = tk.Label(grid, text="—", bg=bg, fg="#b0b0b0",
                                    font=("TkDefaultFont", 11), anchor="w",
                                    width=self._SS_COL_WIDTH)
                cell.grid(row=row, column=c, sticky="w", padx=(10, 0))
                cells.append(cell)
            self._ss_row_cells.append(cells)

        if not rows:
            tk.Label(grid, text="(no faces were detected in this photo)" if not self._ss_hidden
                     else "(every face detected in this photo was too small to identify)",
                     bg=bg, fg="gray").grid(row=FIRST, column=0, columnspan=2,
                                            sticky="w", pady=4)
        elif self._ss_hidden:
            # The face numbers are SlideShow's, so hiding some leaves gaps in
            # them.  Say why, rather than leaving it to be wondered about.
            n = self._ss_hidden
            tk.Label(grid, bg=bg, fg="gray", font=("TkDefaultFont", 8),
                     text=f"({n} more face{'s' if n != 1 else ''} too small to "
                          f"identify, not shown)").grid(
                              row=FIRST+len(rows), column=0, columnspan=2,
                              sticky="w", pady=(6, 2))

        grid.update_idletasks()
        top.update_idletasks()
        self._ss_align_columns(len(columns) + 1)
        self._ss_sync_scrollregion()
        self._ss_matrix_canvas.yview_moveto(0)
        self._ss_matrix_canvas.xview_moveto(0)
        self._ss_header_canvas.xview_moveto(0)

    def _ss_sync_scrollregion(self, _event=None):
        """Tell the scrollbars how much there really is to scroll.

        The matrix is built with "…" where the faces will be and measured
        there and then, but the pictures arrive later and make every row far
        taller.  A region set once is wrong by the time it matters: the rows
        below the fold cannot be reached, the bar shows no thumb because it
        believes everything fits, and a region shorter than the window lets it
        scroll off into blank space.  So this is bound to <Configure> and
        follows whatever the contents do.
        """
        canvas, header = self._ss_matrix_canvas, self._ss_header_canvas
        if canvas is None or header is None:
            return
        try:
            canvas.configure(scrollregion=canvas.bbox("all") or (0, 0, 0, 0))
            # The heading does not scroll vertically, so it is made exactly as
            # tall as it needs: every pixel it takes is one the rows do not get
            header.configure(scrollregion=header.bbox("all") or (0, 0, 0, 0),
                             height=max(self._ss_header_frame.winfo_reqheight(), 1))
            # The sideways scrollbar earns its space only when there is overflow
            widest = max(self._ss_matrix_frame.winfo_reqwidth(),
                         self._ss_header_frame.winfo_reqwidth())
            if widest > canvas.winfo_width():
                self._ss_hscroll.grid()
            else:
                self._ss_hscroll.grid_remove()
        except tk.TclError:
            pass                        # the panel has gone with the mode

    def _ss_align_columns(self, count: int):
        """Give the heading and the rows the same column widths.

        They are two grids in two canvases, so nothing makes their columns
        agree by itself: each would size to its own contents and the ✕ would
        drift away from the names it belongs to.  Widening both to whichever
        is wider settles it.
        """
        top, grid = self._ss_header_frame, self._ss_matrix_frame
        for column in range(count):
            widths = []
            for frame in (top, grid):
                if frame.grid_size()[0] > column:
                    box = frame.grid_bbox(column=column, row=0)
                    if box:
                        widths.append(box[2])
            if widths:
                widest = max(widths)
                top.grid_columnconfigure(column, minsize=widest)
                grid.grid_columnconfigure(column, minsize=widest)

    def _ss_set_rows_and_columns(self, group: list):
        """What the matrix is about to show, and how many faces it is leaving
        out as too small to identify."""
        rows             = _ss_face_rows(group)
        self._ss_rows    = _ss_hide_tiny_unnamed_rows(rows, group)
        self._ss_hidden  = len(rows) - len(self._ss_rows)
        self._ss_columns = _ss_report_columns(group)

    def _ss_set_count(self, group: list):
        """The line above the matrix: which photo, and how its reports became
        the columns beneath.

        Reports and columns are not the same number, and when they differ the
        reason has until now been left to be worked out: two reports saying
        exactly the same thing share one column, and a report saying nothing at
        all gets none while still having to be marked done.  Saying which
        turns a puzzle into a fact.
        """
        reports = len(group)
        columns = len(self._ss_columns)
        text = (f"Photo {self._ss_group_index + 1} of {len(self._ss_groups)}"
                f"   —   {reports} report{'s' if reports != 1 else ''}")
        if columns < reports:
            shown = sum(len(c["records"]) for c in self._ss_columns)
            said = []
            if shown > columns:                 # some column carries more than one
                said.append("identical ones share a column")
            if reports > shown:
                said.append(f"{reports - shown} said nothing")
            text += (f" in {columns} column{'s' if columns != 1 else ''}"
                     + (f" — {', '.join(said)}" if said else ""))
        self._ss_count_var.set(text)

    @property
    def _ss_group(self) -> list:
        """The records for the photo under review."""
        if 0 <= self._ss_group_index < len(self._ss_groups):
            return self._ss_groups[self._ss_group_index]
        return []

    def _show_ss_photo(self):
        group = self._ss_group
        if not group:
            return
        rec = group[0]                  # the album and photo id are the same for all
        # Blank the editor side at once: it must not keep showing the previous
        # photo while this one is fetched from Piwigo
        self._clear_editor()
        self._ss_face_hl_ids = []       # _clear_editor wiped the canvas
        self.photo_label_var.set("Loading…")

        self._ss_album_var.set(str(rec.get("album") or ""))
        self._ss_prev_btn.config(
            state="normal" if self._ss_group_index > 0 else "disabled")
        self._ss_next_btn.config(
            state="normal" if self._ss_group_index < len(self._ss_groups) - 1
            else "disabled")

        self._ss_face_thumbs = {}       # another photo, so other faces
        self._ss_set_rows_and_columns(group)
        self._ss_set_count(group)       # after the columns: it describes them
        self._ss_build_matrix(self._ss_rows, self._ss_columns)

        # Load the photo: the editor side by id, and the face thumbnails from it
        self._ss_load_gen += 1
        pid = rec.get("photo id")
        if pid is None:
            self._ss_photo_unavailable(
                "No photo to show",
                "These reports carry no Piwigo photo id.")
            return
        self._ss_set_busy(True)         # fetching it can take a noticeable while
        threading.Thread(target=self._ss_worker_load_photo,
                         args=(self._ss_rows, int(pid), self._ss_load_gen),
                         daemon=True).start()

    _SS_STILL_READABLE = ("The reports beside it are still readable.  Use "
                          "Reject to clear them and move on.")

    def _ss_photo_unavailable(self, heading: str, why: str, advice: str = ""):
        """Say on the photo side that there is no photo to show, and why.

        The reports still stand -- they are read from the log, not the server
        -- so the review is usable; what must not happen is the pane sitting at
        "Loading…" as though it were still trying, which reads as a hang rather
        than as an answer.  An empty queue has nothing beside it to read, so it
        passes advice of its own.
        """
        self._ss_set_busy(False)
        self.photo_label_var.set(heading)
        self.set_status(f"{heading}: {why}")
        try:
            self.canvas.delete("all")
            width  = max(self.canvas.winfo_width(), 1)
            height = max(self.canvas.winfo_height(), 1)
            self.canvas.create_text(
                width // 2, height // 2, fill="#c0c0c0", justify="center",
                font=("TkDefaultFont", 11),
                width=max(width - 40, 100),
                text=f"{heading}\n\n{why}\n\n{advice or self._SS_STILL_READABLE}")
        except tk.TclError:
            pass                        # the canvas has gone with the mode

    # ── Ringing the hovered face on the photo ────────────────────────────────
    def _ss_highlight_face(self, box):
        """Ring the face at box on the editor canvas while its thumbnail is
        hovered.  Draws nothing unless the photo on show really is this
        record's, unedited and loaded -- the logged boxes are in the original
        photo's coordinates, which a crop or rotate would invalidate."""
        self._ss_clear_face_highlight()
        if self._mode != MODE_REVIEW or not self._ss_group:
            return
        rec = self._ss_group[0]
        img = self._current_image_dict
        if (img is None or self._viewer_image is None
                or self._photo_display_rect is None
                or self._edit_history                       # edited: mapping is stale
                or img.get("id") != rec.get("photo id")
                or not (isinstance(box, (list, tuple)) and len(box) == 4)):
            return
        try:
            circle = _ss_face_circle_on_canvas(
                box, (img.get("width") or 0, img.get("height") or 0),
                self._photo_display_rect)
        except (TypeError, ValueError):
            circle = None
        if circle is None:
            logger.debug(f"Face box {box} does not fit photo "
                         f'{img.get("width")}x{img.get("height")} -- not ringed')
            return
        # A dark ring under a bright one, so it shows against any photograph
        self._ss_face_hl_ids = [
            self.canvas.create_oval(*circle, outline=_SS_FACE_RING_DARK, width=5),
            self.canvas.create_oval(*circle, outline=_SS_FACE_RING, width=2)]

    def _ss_clear_face_highlight(self, _event=None):
        for item in self._ss_face_hl_ids:
            try:
                self.canvas.delete(item)
            except Exception:
                pass                        # canvas already gone (mode exited)
        self._ss_face_hl_ids = []

    @staticmethod
    def _ss_select_all(event):
        """Ctrl+A in a record cell selects the whole of it.

        Tk gives Ctrl+A its emacs meaning -- go to the start of the line -- so
        the gesture everyone reaches for did nothing, which matters most on a
        cell too narrow to show what it holds.
        """
        widget = event.widget
        if isinstance(widget, tk.Text):
            widget.tag_add("sel", "1.0", "end-1c")
        else:
            widget.selection_range(0, "end")
            widget.icursor("end")
        return "break"

    def _ss_expand_cell(self, cell):
        """A clicked name is boxed, and widened over the columns to its right
        so that more of it shows.

        The cell is read-only and the reports beside it are still in the log,
        so covering them for as long as the click lasts costs nothing -- and it
        is the only way to see a name that runs past the end of its column
        without selecting it blind.
        """
        if self._ss_expanded is cell:
            return
        self._ss_collapse_cell()
        info = cell.grid_info()
        column = int(info.get("column", 1))
        # Everything from this column to the last: in the last column there is
        # nothing to the right to borrow, so it gets the box and no more
        span = max(1, len(self._ss_columns) - column + 1)
        self._ss_expanded = cell
        self._ss_expanded_grid = {"column": column,
                                  "columnspan": int(info.get("columnspan", 1)),
                                  "sticky": info.get("sticky", "w")}
        cell.config(relief="solid", bd=1)
        cell.grid_configure(columnspan=span, sticky="we")
        cell.lift()                     # over the cells it now covers

    def _ss_collapse_cell(self, _event=None):
        """Put the expanded cell back where it was."""
        cell, self._ss_expanded = self._ss_expanded, None
        if cell is None:
            return
        try:
            cell.config(relief="flat", bd=0)
            cell.grid_configure(**self._ss_expanded_grid)
        except tk.TclError:
            pass                        # the matrix was rebuilt under us

    @staticmethod
    def _ss_hidden_text(widget, text: str) -> str:
        """The cell's full text when it does not fit, for a tooltip; nothing
        when all of it is on show and a tooltip would only be in the way."""
        try:
            width = widget.winfo_width()
            if width <= 1:              # not laid out yet: assume it fits
                return ""
            needed = tkfont.Font(font=widget.cget("font")).measure(text)
            return text if needed > width - 8 else ""
        except Exception:
            return ""

    def _ss_show_thumb(self, label, key):
        """Put an already-cut face picture on a freshly built row.

        The matrix is rebuilt whenever a report is dismissed, which throws away
        the labels the photo's load had filled in -- and that load is long
        over, so nothing would fill the new ones.  The pictures are kept by
        face for as long as the photo is on show, so the column of faces
        survives closing a column beside it.
        """
        pair = self._ss_face_thumbs.get(key)
        if pair is None:
            return                      # not cut yet: the load will do it
        label._plain_thumb, label._hl_thumb = pair
        label.config(image=pair[0], text="", width=0)

    # ── One hovered face, whichever half of the screen the pointer is in ─────
    def _ss_set_hover(self, index: "int | None"):
        """Make this row's face the hovered one: its row lights up and it is
        ringed on the photo.  None means nothing is hovered.

        Everything that hovers a face comes through here -- the thumbnails on
        the right, and the photo itself on the left -- so the two directions
        cannot drift apart, and only one face is ever lit.
        """
        if index == self._ss_hover:
            return                          # already showing: do no work
        if self._ss_hover is not None:
            self._ss_tint_row(self._ss_hover, False)
        self._ss_clear_face_highlight()
        self._ss_hover = index
        if index is None:
            return
        self._ss_tint_row(index, True)
        if 0 <= index < len(self._ss_rows):
            self._ss_highlight_face(self._ss_rows[index].get("box"))

    def _ss_face_at(self, x: float, y: float) -> "int | None":
        """Which face's circle the point (x, y) falls in on the photo canvas.

        The smallest wins where circles overlap, so a face in front of a larger
        one can still be picked out.  Nothing is found once the photo has been
        edited: the logged boxes are in the original's coordinates, and a crop
        or rotate makes them meaningless.
        """
        img = self._current_image_dict
        if (img is None or self._photo_display_rect is None or self._edit_history
                or not self._ss_rows):
            return None
        size = (img.get("width") or 0, img.get("height") or 0)
        best, best_radius = None, None
        for i, face in enumerate(self._ss_rows):
            box = face.get("box")
            if not (isinstance(box, (list, tuple)) and len(box) == 4):
                continue
            try:
                circle = _ss_face_circle_on_canvas(box, size, self._photo_display_rect)
            except (TypeError, ValueError):
                circle = None
            if circle is None:
                continue
            x0, y0, x1, y1 = circle
            cx, cy, radius = (x0 + x1)/2, (y0 + y1)/2, (x1 - x0)/2
            if radius <= 0:
                continue
            if ((x - cx)**2 + (y - cy)**2 <= radius*radius
                    and (best_radius is None or radius < best_radius)):
                best, best_radius = i, radius
        return best

    def _ss_on_canvas_motion(self, event):
        """Moving over a face on the photo lights its row, the same way moving
        over the row rings the face."""
        if self._mode != MODE_REVIEW:
            return
        self._ss_set_hover(self._ss_face_at(self.canvas.canvasx(event.x),
                                            self.canvas.canvasy(event.y)))

    def _ss_tint_row(self, index: int, on: bool):
        """Light up one face row.

        The round thumbnail cannot simply sit on a different colour: its
        corners, outside the circle, have the panel's background baked into
        them.  A second copy cut against the highlight colour is made when the
        thumbnails are, and swapped in here.
        """
        if not (0 <= index < len(self._ss_row_cells)):
            return
        bg = _SS_ROW_HL_BG if on else self._ss_faces_bg
        for widget in self._ss_row_cells[index]:
            try:
                widget.config(bg=bg)
                # A read-only Entry shows readonlybackground, not bg, so the
                # name cells would stay pale while the rest of the row lit up
                if "readonlybackground" in widget.keys():
                    widget.config(readonlybackground=bg)
            except tk.TclError:
                pass                        # the matrix was rebuilt under us
        if index < len(self._ss_face_labels):
            label = self._ss_face_labels[index]
            thumb = getattr(label, "_hl_thumb" if on else "_plain_thumb", None)
            if thumb is not None:
                try:
                    label.config(image=thumb)
                except tk.TclError:
                    pass

    def _ss_step(self, delta: int):
        """Prev and Next move a whole photo at a time, reports and all.

        Moving on settles nothing: the reports here keep whatever done status
        they already had, so a photo passed over comes round again.  Only work
        typed into the editor and not yet uploaded is at risk, and that is what
        _ss_confirm_discard asks about.
        """
        new = self._ss_group_index + delta
        if not (0 <= new < len(self._ss_groups)):
            return
        if not self._ss_confirm_discard():
            return
        self._ss_group_index = new
        self._show_ss_photo()

    # Widgets that use the arrow keys themselves; stepping photos would steal them
    _TEXT_ENTRY_CLASSES = ("Entry", "TEntry", "Text", "TCombobox", "Spinbox",
                           "TSpinbox", "Listbox")

    def _ss_arrow_step(self, event):
        """Left and Right walk the photos -- unless the caret is in a field,
        where the arrows have to keep moving it."""
        focus = self.root.focus_get()
        if focus is not None and focus.winfo_class() in self._TEXT_ENTRY_CLASSES:
            return
        self._ss_step(-1 if event.keysym == "Left" else +1)
        return "break"

    def _ss_set_busy(self, busy: bool):
        """A wait cursor while a photo is being fetched from Piwigo.  The photo
        canvas carries its own cursor, so it has to be told separately."""
        try:
            self.root.config(cursor="watch" if busy else "")
            self.canvas.config(cursor="watch" if busy else "crosshair")
            self.root.update_idletasks()        # show it before the wait begins
        except tk.TclError:
            pass                                # the window is on its way out

    def _ss_mark_records_done(self, records: list) -> "tuple[bool, Path|None]":
        """Write done into the log for each of these records.

        Returns (all_marked, completed_log).  A record that cannot be found is
        reported and left alone rather than being dropped silently.
        """
        # Where these reports were read from, which is not necessarily the
        # setting any more: changing the setting reloads the review, but a
        # reload refused over unsaved edits leaves these ones still on screen.
        source = self._ss_source
        # With no logs to write back to there is nowhere to record the mark --
        # say so rather than reporting every record as missing
        if not _ss_logs_in(source):
            messagebox.showwarning(
                "Review SS Comments",
                "The SlideShow logs are not set, or are no longer reachable, "
                "so nothing can be marked done.", parent=self.root)
            return False, None

        completed, missing = None, []
        for rec in records:
            found, done_log = _ss_mark_record_done_in_log(source, rec)
            if found:
                rec["done"] = True
                completed = done_log or completed
            else:
                missing.append(rec)
        if missing:
            messagebox.showwarning(
                "Review SS Comments",
                f"{len(missing)} of these reports could not be found in the "
                "SlideShow logs, so they have not been marked done.\n\nHas a "
                "log been moved or rewritten while the review was open?",
                parent=self.root)
        return not missing, completed

    def _ss_after_marking(self, completed):
        """Move on once some reports have been dealt with: drop the ones now
        done, and advance when a photo has none left."""
        group = self._ss_group
        group[:] = [r for r in group if not r.get("done")]
        if group:                       # reports remain: redraw this photo
            self._ss_set_rows_and_columns(group)
            self._ss_build_matrix(self._ss_rows, self._ss_columns)
            self._ss_set_count(group)
            if completed is not None:
                self.set_status(f'Log finished — renamed "{completed.name}".')
            return

        del self._ss_groups[self._ss_group_index]
        if not self._ss_groups:
            messagebox.showinfo("Review SS Comments",
                                "All reports have been reviewed.",
                                parent=self.root)
            self._exit_ss_review()
            return
        self._ss_group_index = min(self._ss_group_index, len(self._ss_groups) - 1)
        self._show_ss_photo()
        if completed is not None:       # after _show_ss_photo, which sets status
            self.set_status(f'Log finished — renamed "{completed.name}".')

    def _ss_dismiss_column(self, column: dict):
        """The ✕ on a column: that report is dealt with.  Its records are marked
        done and the column goes, the rest closing up to the left."""
        if not self._ss_confirm_discard():
            return
        _, completed = self._ss_mark_records_done(column.get("records") or [])
        self._ss_after_marking(completed)

    def _ss_reject_reports(self):
        """Reject: nothing here is wanted.  Every report on this photo
        is marked done -- in the log, so it is not offered again on a later run
        either -- and the next photo comes up."""
        if not self._ss_confirm_discard():
            return
        # Rejecting means the typing was not wanted: forget it, so it cannot
        # come back if this photo turns up again
        self.custom_data.pop((self._current_image_dict or {}).get("id"), None)
        _, completed = self._ss_mark_records_done(list(self._ss_group))
        self._clear_editor()
        self._ss_after_marking(completed)

    def _ss_mark_done(self, discard_fields: bool = False):
        """Every report on this photo is settled -- called after an upload, the
        corrections having been applied."""
        if not self._ss_confirm_discard():
            return
        if discard_fields:
            self.custom_data.pop((self._current_image_dict or {}).get("id"), None)
            self._clear_editor()
        _, completed = self._ss_mark_records_done(list(self._ss_group))
        self._ss_after_marking(completed)

    def _ss_worker_load_photo(self, rows: list, photo_id: int, gen: int):
        """Fetch the photo's info (for the editor) and, when faces were
        detected, an image to cut the row thumbnails from."""
        rec = {"faces": rows}       # the worker only asks whether there are faces
        try:
            creds  = _store.load_credentials()
            params = _store.load_op_params()
            verify = creds.get("verify_ssl", True)
            client = AlbumHierarchy.PiwigoClient(
                creds["url"], creds["username"], creds["password"],
                verify_ssl=verify,
                rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
            client.login(creds["username"], creds["password"])
            try:
                info = client.get_image_info(photo_id)
                img  = None
                scale = 1.0
                if rec.get("faces"):
                    # The logged boxes are in original-image coordinates, but the
                    # original can be slow to fetch -- use a mid-size derivative
                    # and scale the boxes to it instead.
                    url = None
                    try:
                        orig_w = int(info.get("width") or 0)
                    except (TypeError, ValueError):
                        orig_w = 0
                    for key in ("large", "xlarge", "xxlarge"):
                        dv = (info.get("derivatives") or {}).get(key) or {}
                        try:
                            dv_w = int(dv.get("width") or 0)
                        except (TypeError, ValueError):
                            dv_w = 0
                        if dv.get("url") and dv_w and orig_w:
                            url, scale = dv["url"], dv_w / orig_w
                            break
                    if url is None:
                        url = (info.get("element_url") or info.get("high_url")
                               or _pick_derivative_url(info, ("xxlarge", "xlarge", "large")))
                        scale = 1.0
                    if url:
                        with warnings.catch_warnings():
                            if not verify:
                                warnings.simplefilter(
                                    "ignore", urllib3.exceptions.InsecureRequestWarning)
                            r = client.session.get(url, timeout=60)
                        r.raise_for_status()
                        img = Image.open(BytesIO(r.content))
                        img.load()
                        if img.mode != "RGB":
                            img = img.convert("RGB")
            finally:
                _logout(client)

            def _apply(info=info, img=img, scale=scale):
                # A superseded load leaves the cursor alone: the load that
                # replaced it is still running and will clear it when it lands
                if gen != self._ss_load_gen or self._mode != MODE_REVIEW:
                    return
                # This fetched the photo's details and a copy to cut the face
                # thumbnails from; the photo the editor shows is downloaded by
                # _on_thumb_click, and that is the long part.  The wait cursor
                # stays on until it lands -- unless there is nothing to fetch.
                if not self._on_thumb_click(info):
                    self._ss_photo_unavailable(
                        f"Photo {photo_id} cannot be shown",
                        "Piwigo has no image file for it.")
                if img is not None:
                    # The labels were built from these same rows, in this order
                    for lbl, face in zip(self._ss_face_labels, rows):
                        box = face.get("box")
                        if not (isinstance(box, (list, tuple)) and len(box) == 4):
                            continue
                        try:
                            scaled = [v * scale for v in box]
                            # Two copies: the circle's corners carry whatever
                            # colour it was cut against, so the hover tint needs
                            # its own or the row shows a square of the old one
                            thumb = _round_face_thumb(img, scaled,
                                                      self._ss_faces_bg_rgb)
                            hl = _round_face_thumb(img, scaled, _SS_ROW_HL_BG_RGB)
                        except Exception:
                            logger.warning(f"Face thumbnail failed for box {box}",
                                           exc_info=True)
                            continue
                        # Kept by face, not by label: the labels are rebuilt
                        # every time a report is dismissed
                        self._ss_face_thumbs[face["key"]] = (thumb, hl)
                        lbl._plain_thumb, lbl._hl_thumb = thumb, hl
                        lbl.config(image=thumb, text="", width=0)
                elif rows:
                    for lbl in self._ss_face_labels:
                        lbl.config(text="(n/a)")
            self.root.after(0, _apply)
        except Exception as e:
            logger.warning(f"Could not load photo {photo_id} for SS review: {e}")

            def failed(e=e):
                if gen != self._ss_load_gen or self._mode != MODE_REVIEW:
                    return
                if _is_missing_photo(e):
                    # The log outlives the photo: a report can name a photo
                    # that has since been deleted from Piwigo
                    self._ss_photo_unavailable(
                        f"Photo {photo_id} is no longer on Piwigo",
                        "It has been deleted since this report was written.")
                else:
                    self._ss_photo_unavailable(
                        f"Photo {photo_id} could not be loaded", str(e))
            self.root.after(0, failed)

    # -----------------------------------------------------------------------
    # Unified thumbnail press / motion / release  (both sides, click + drag)
    # -----------------------------------------------------------------------
    _DRAG_THRESHOLD = 5   # pixels of movement before a press becomes a drag

    def _on_cell_press(self, event, img_dict: dict, cell: tk.Frame, side: str):
        self._press_pos = (event.x_root, event.y_root)
        self._drag_source_side = side
        self._drag_batch = []

    def _on_cell_motion(self, event, img_dict: dict, cell: tk.Frame, side: str):
        if self._press_pos is None:
            return
        dx = abs(event.x_root - self._press_pos[0])
        dy = abs(event.y_root - self._press_pos[1])
        if dx < self._DRAG_THRESHOLD and dy < self._DRAG_THRESHOLD:
            return
        if self._drag_window is None and not self._drag_batch:
            self._start_drag(event, img_dict, side)
        if self._drag_window:
            self._drag_window.wm_geometry(f"+{event.x_root + 10}+{event.y_root + 10}")
            self._update_drag_hover_label(event)
            # Re-evaluate copy vs move as Ctrl may have been released since drag started
            is_copy = self._ctrl_held
            if is_copy != self._drag_is_copy:
                self._drag_is_copy = is_copy
                if self._drag_op_label is not None:
                    n = len(self._drag_batch)
                    txt = "COPY" if is_copy else "MOVE"
                    if n > 1:
                        txt += f"  \u00d7{n}"
                    self._drag_op_label.configure(text=txt)

    def _on_cell_release(self, event, img_dict: dict, cell: tk.Frame, side: str):
        was_drag = self._drag_window is not None
        if self._drag_window is not None:
            self._drag_window.destroy()
            self._drag_window = None
        self._press_pos = None
        # Both labels lived in that window; keeping the references would leave
        # them pointing at destroyed widgets
        self._drag_op_label    = None
        self._drag_hover_label = None

        if was_drag:
            self._drag_is_copy = self._ctrl_held  # final check: Ctrl held at drop = copy
            self._execute_drop(event)
        elif self._double_click_pending:
            self._double_click_pending = False   # swallow the spurious 2nd release
        elif self._mode == MODE_EDIT and side == 'left':
            self._edit_clicked_photo(img_dict, cell)
        else:
            self._toggle_side_selection(img_dict.get("id"), cell, side)

    def _edit_clicked_photo(self, img_dict: dict, cell: tk.Frame):
        """Edit Photos: a click puts the photo in the editor, and the photo in
        the editor is the one photo selected -- clicks do not add up."""
        image_id = img_dict.get("id")
        shown = self._current_image_dict
        if shown is None or shown.get("id") != image_id:
            if not self._open_photo_in_editor(img_dict):
                return                          # stayed with the photo it has
        self._clear_side_selection('left')
        self._source_panel.selected_ids.add(image_id)
        self._apply_cell_bg(cell, selected=True)

    def _on_cell_double(self, img_dict: dict):
        """Open the photo editor dialog on double-click."""
        self._double_click_pending = True
        if self._drag_window is not None:
            self._drag_window.destroy()
            self._drag_window = None
        self._drag_op_label    = None
        self._drag_hover_label = None
        # Emptying the batch is what stops a drop; _drag_source_side keeps its
        # last real value rather than becoming None, which its type does not allow
        self._drag_batch = []
        self._press_pos = None
        # In Edit Photos the first click of the two has opened it already
        if self._mode != MODE_EDIT:
            self._open_photo_in_editor(img_dict)

    def _start_drag(self, event, img_dict: dict, side: str):
        self._drag_is_copy = self._ctrl_held
        image_id = img_dict.get("id")
        if side == 'left':
            sel_ids = self._source_panel.selected_ids
            images   = self._source_panel.album_images
            cache    = self._source_panel.thumb_cache
        else:
            sel_ids = self._target_panel.selected_ids
            images   = self._target_panel.album_images
            cache    = self._target_panel.thumb_cache

        if image_id in sel_ids:
            self._drag_batch = [d for d in images if d.get("id") in sel_ids]
        else:
            self._drag_batch = [img_dict]

        pil = cache.get(image_id)
        if pil and PIL_AVAILABLE:
            preview = pil.copy()
            preview.thumbnail((80, 80), Image.Resampling.LANCZOS)
            self._drag_tk_ref = ImageTk.PhotoImage(preview)
        else:
            self._drag_tk_ref = None
        win = tk.Toplevel(self.root)
        win.wm_overrideredirect(True)
        win.attributes("-alpha", 0.75)
        win.wm_geometry(f"+{event.x_root + 10}+{event.y_root + 10}")
        tk.Label(win, image=self._drag_tk_ref if self._drag_tk_ref else None,
                 text="" if self._drag_tk_ref else "\u2b06",
                 bg="#add8e6", relief="solid", borderwidth=1).pack()
        n = len(self._drag_batch)
        label_text = "COPY" if self._drag_is_copy else "MOVE"
        if n > 1:
            label_text += f"  \u00d7{n}"
        self._drag_op_label = tk.Label(win, text=label_text, bg="#add8e6",
                                       font=("TkDefaultFont", 8, "bold"))
        self._drag_op_label.pack()
        self._drag_hover_label = tk.Label(win, text="", bg="#fffacd",
                                          font=("TkDefaultFont", 8, "italic"),
                                          padx=4, pady=2)
        # Packed/unpacked dynamically as cursor moves over tree nodes
        self._drag_window = win

    def _execute_drop(self, event):
        """Called after drag ends; detects destination and executes immediately."""
        if not self._drag_batch:
            return

        src_side     = self._drag_source_side
        src_album_id = (self.current_album_id if src_side == 'left'
                        else self.target_album_id)
        op = 'copy' if self._drag_is_copy else 'move'

        # ── Drop on a hierarchy tree node ────────────────────────────────────
        tree_hit = self._hit_tree_node(event)
        if tree_hit is not None:
            dst_album_id, dst_album_name, dst_side = tree_hit
            if src_album_id is not None and dst_album_id == src_album_id:
                self._drag_batch = []
                return
            batch = list(self._drag_batch)
            self._drag_batch = []
            self._execute_move_copy(batch, op, src_side, src_album_id, dst_album_id)
            return

        # ── Drop on a thumbnail grid ──────────────────────────────────────────
        widget_under = self.root.winfo_containing(event.x_root, event.y_root)
        dst_side = self._widget_side(widget_under)

        if dst_side is None or dst_side == src_side:
            self._drag_batch = []
            return

        if src_side == 'left':
            dst_album_id = self.target_album_id
            dst_images   = self._target_panel.album_images
        else:
            dst_album_id = self.current_album_id
            dst_images   = self._source_panel.album_images

        if dst_album_id is None:
            self._drag_batch = []
            self._show_over_target(
                "No Album Selected",
                "Please select an album on the destination side before moving or copying.")
            return

        dst_ids = {d.get("id") for d in dst_images}
        already    = [d for d in self._drag_batch if d.get("id") in dst_ids]
        to_process = [d for d in self._drag_batch if d.get("id") not in dst_ids]

        if already:
            names = "\n  ".join(
                d.get("file") or d.get("name") or str(d.get("id")) for d in already)
            self._show_over_target(
                "Already in Destination Album",
                f"{len(already)} photo(s) already exist in the destination "
                f"and were skipped:\n\n  {names}")

        self._drag_batch = []
        if not to_process:
            return

        self._execute_move_copy(to_process, op, src_side, src_album_id, dst_album_id)

    def _on_grid_drop(self, event, side: str):
        """ButtonRelease-1 on empty canvas area — clear selection for that side."""
        self._clear_side_selection(side)

    # -----------------------------------------------------------------------
    # Selection helpers (symmetric for both sides)
    # -----------------------------------------------------------------------
    def _toggle_side_selection(self, image_id, cell: tk.Frame, side: str):
        ids = self._source_panel.selected_ids if side == 'left' else self._target_panel.selected_ids
        if image_id in ids:
            ids.discard(image_id)
            self._apply_cell_bg(cell, selected=False)
        else:
            ids.add(image_id)
            self._apply_cell_bg(cell, selected=True)
        total = len(self._source_panel.selected_ids) + len(self._target_panel.selected_ids)
        self.set_status(f"{total} photo{'s' if total != 1 else ''} selected" if total else "Ready")

    def _apply_cell_bg(self, cell: tk.Frame, selected: bool):
        bg = "#1a6b9a" if selected else "#3a3a3a"
        fg = "#ffffff"  if selected else "#dddddd"
        try:
            for child in cell.winfo_children():
                child.configure(bg=bg)
                if isinstance(child, tk.Label) and child.cget("fg") in ("#dddddd", "#ffffff"):
                    child.configure(fg=fg)
            cell.configure(bg=bg, relief="sunken" if selected else "flat")
        except Exception:
            pass

    def _clear_side_selection(self, side: str):
        if side == 'left':
            for iid in list(self._source_panel.selected_ids):
                cell = self._source_panel.cell_by_id.get(iid)
                if cell:
                    self._apply_cell_bg(cell, selected=False)
            self._source_panel.selected_ids.clear()
        else:
            for iid in list(self._target_panel.selected_ids):
                cell = self._target_panel.cell_by_id.get(iid)
                if cell:
                    self._apply_cell_bg(cell, selected=False)
            self._target_panel.selected_ids.clear()

    def _clear_selection(self):
        self._clear_side_selection('left')
        self._clear_side_selection('right')

    def _show_over_target(self, title: str, message: str):
        """Show a warning dialog centred over the Target Album panel."""
        self.root.update_idletasks()
        tx = self._target_panel.frame.winfo_rootx()
        ty = self._target_panel.frame.winfo_rooty()
        tw = self._target_panel.frame.winfo_width()
        th = self._target_panel.frame.winfo_height()

        dlg = tk.Toplevel(self.root)
        dlg.title(title)
        dlg.resizable(False, False)
        dlg.grab_set()

        tk.Label(dlg, text=message, wraplength=320,
                 justify="left", padx=16, pady=12).pack()
        ttk.Button(dlg, text="OK", command=dlg.destroy).pack(pady=(0, 10))

        dlg.update_idletasks()
        dw = dlg.winfo_reqwidth()
        dh = dlg.winfo_reqheight()
        x = tx + (tw - dw) // 2
        y = ty + (th - dh) // 2
        dlg.geometry(f"{dw}x{dh}+{x}+{y}")
        dlg.wait_window()

    def _widget_side(self, widget) -> str | None:
        """Return 'left', 'right', or None depending on which panel widget belongs to."""
        if widget is None:
            return None
        w = widget
        while w is not None:
            if w == self._target_panel.frame:
                return 'right'
            if w == self._source_panel.frame:
                return 'left'
            try:
                w = w.master
            except Exception:
                break
        return None

    def _update_drag_hover_label(self, event):
        """Show/hide an album-name label in the drag window based on cursor position."""
        lbl = getattr(self, '_drag_hover_label', None)
        if lbl is None:
            return
        hit = self._hit_tree_node(event)
        if hit is not None:
            _, fullname, _ = hit
            short_name = fullname.rsplit(" / ", 1)[-1]
            lbl.config(text=f"\u27a1 {short_name}")
            lbl.pack(fill="x")
        else:
            lbl.pack_forget()
        # Force the window to resize around the (possibly shown/hidden) label
        if self._drag_window:
            self._drag_window.update_idletasks()

    def _hit_tree_node(self, event) -> tuple | None:
        """Return (album_id, fullname, side) if the event lands on a tree row, else None."""
        widget = self.root.winfo_containing(event.x_root, event.y_root)
        if widget is self._source_panel.tree:
            tree = self._source_panel.tree
            side = 'left'
            fullname_map = self._source_panel.tree_fullname_by_iid
        elif widget is self._target_panel.tree:
            tree = self._target_panel.tree
            side = 'right'
            fullname_map = self._target_panel.tree_fullname_by_iid
        else:
            return None
        y = event.y_root - tree.winfo_rooty()
        iid = tree.identify_row(y)
        if not iid:
            return None
        return int(iid), fullname_map.get(iid, iid), side

    # -----------------------------------------------------------------------
    # Immediate move/copy execution
    # -----------------------------------------------------------------------
    def _execute_move_copy(self, batch: list, op: str,
                           src_side: str, src_album_id: int, dst_album_id: int):
        """Execute copy or move for all items in batch immediately in a background thread."""
        total = len(batch)

        verb = 'Moving' if op == 'move' else 'Copying'
        if not self._confirm_upload_allowed(
                f"This would {op} {total} photo(s) between albums on Piwigo."):
            self.set_status(f"{op.capitalize()} cancelled — uploading is turned off.")
            return

        sop = self._begin_server_op(f"{verb} {total} photo(s)")
        set_stage, advance, close_dlg = self._make_progress_dialog(
            title=f"{verb} Photos",
            heading=f"{verb} {total} photo(s)…",
            total=max(total, 1),
            on_cancel=sop.cancel.set)

        def worker():
            errors    = []
            n_ok      = 0
            undo_items = []   # {image_id, name, original_cats}
            client    = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])

                for i, d in enumerate(batch):
                    if sop.cancel.is_set():
                        break               # stop between photos, never inside one
                    image_id = d.get("id")
                    name = d.get("file") or d.get("name") or str(image_id)
                    set_stage(f"{'Moving' if op == 'move' else 'Copying'}: {name}")
                    try:
                        info = client.get_image_info(image_id)
                        original_cats = [int(c["id"]) for c in info.get("categories", [])]
                        if op == 'copy':
                            if dst_album_id not in original_cats:
                                client.set_image_categories(
                                    image_id, original_cats + [dst_album_id])
                        else:
                            new_cats = [c for c in original_cats if c != src_album_id]
                            if dst_album_id not in new_cats:
                                new_cats.append(dst_album_id)
                            if new_cats != original_cats:
                                client.set_image_categories(image_id, new_cats)
                        undo_items.append({'image_id': image_id, 'name': name,
                                           'original_cats': original_cats,
                                           'img_dict': d})
                        n_ok += 1
                    except Exception as e:
                        errors.append(f"{name}: {e}")
                    advance(i + 1)
            except Exception as e:
                errors.append(f"Connection error: {e}")
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)

            def finish():
                close_dlg()
                if errors:
                    messagebox.showerror(
                        "Move/Copy Errors", "\n".join(errors), parent=self.root)
                if undo_items:
                    self._move_undo_stack.append({
                        'description': f"{op.capitalize()} {len(undo_items)} photo(s)",
                        'items': undo_items,
                    })
                stopped = sop.cancel.is_set()
                self.set_status(
                    (f"{op.capitalize()} stopped: " if stopped
                     else f"{op.capitalize()} complete: ")
                    + f"{n_ok} of {total} done"
                    + (f", {len(errors)} error(s)" if errors else "")
                    + ("  (Ctrl+Z to undo)" if undo_items else ""))
                self._apply_move_copy_locally(undo_items, op, src_album_id, dst_album_id)

            self.root.after(0, finish)

        threading.Thread(target=worker, daemon=True).start()

    @staticmethod
    def _adjust_tree_count(tree, album_id: int, delta: int):
        """Walk album_id and all its ancestors in tree, adjusting the displayed count by delta."""
        iid = str(album_id)
        while iid and tree.exists(iid):
            text = tree.item(iid, "text")
            m = re.match(r'^(.*)\s+\((\d[\d,]*)\)$', text)
            if m:
                name  = m.group(1)
                count = int(m.group(2).replace(",", "")) + delta
                count = max(0, count)
                tree.item(iid, text=f"{name}  ({count:,})")
            iid = tree.parent(iid)

    def _panel_for_album(self, album_id: "int | None") -> "ThumbnailPanel | None":
        """Return whichever panel is currently showing album_id, or None."""
        for p in (self._source_panel, self._target_panel):
            if p.shown_album_id == album_id:
                return p
        return None

    def _apply_move_copy_locally(self, succeeded: list, op: str,
                                 src_album_id: int, dst_album_id: int):
        """Update panels in-place after a successful move/copy; fall back to full reload if needed.

        Panels are identified by which album they are currently displaying (shown_album_id),
        so this works regardless of which side is source or destination.
        """
        src_panel = self._panel_for_album(src_album_id)
        dst_panel = self._panel_for_album(dst_album_id)

        if src_panel is None and dst_panel is None:
            self._load_album_photos()
            if self.target_album_id is not None:
                self._load_target_album_photos()
            return

        for item in succeeded:
            image_id = item['image_id']
            img_dict = item['img_dict']

            # Remove from source panel on move
            if op == 'move' and src_panel is not None:
                cell = src_panel.cell_by_id.pop(image_id, None)
                if cell:
                    src_panel.thumb_cells = [c for c in src_panel.thumb_cells if c != cell]
                    cell.destroy()
                src_panel.selected_ids.discard(image_id)
                src_panel.album_images = [d for d in src_panel.album_images
                                          if d.get("id") != image_id]

            # Add to destination panel (move or copy)
            if dst_panel is not None and image_id not in dst_panel.cell_by_id:
                dst_panel.album_images.append(img_dict)
                # Reuse cached thumbnail from source panel if available
                if (src_panel is not None
                        and image_id not in dst_panel.thumb_cache
                        and image_id in src_panel.thumb_cache):
                    dst_panel.thumb_cache[image_id] = src_panel.thumb_cache[image_id]
                dst_panel.add_cell(image_id, img_dict)

        def _reflow_panel(panel):
            panel.reflow()
            n = len(panel.album_images)
            count_var = (self.thumb_count_var if panel is self._source_panel
                         else self.target_thumb_count_var)
            count_var.set(f"{n} photo{'s' if n != 1 else ''}")

        if src_panel is not None and op == 'move':
            _reflow_panel(src_panel)
        elif src_panel is None and op == 'move':
            self._load_album_photos()
            if self.target_album_id is not None:
                self._load_target_album_photos()

        if dst_panel is not None:
            _reflow_panel(dst_panel)

        # Update album counts in both trees
        n = len(succeeded)
        if n:
            for panel in (self._source_panel, self._target_panel):
                if op == 'move':
                    self._adjust_tree_count(panel.tree, src_album_id, -n)
                self._adjust_tree_count(panel.tree, dst_album_id, +n)

    # -----------------------------------------------------------------------
    # Album drag-and-drop  (tree → opposite panel's tree or thumbnail area)
    # -----------------------------------------------------------------------

    @staticmethod
    def _widget_is_under(widget, ancestor) -> bool:
        """Return True if widget is ancestor or a descendant of it."""
        w = widget
        while w is not None:
            if w is ancestor:
                return True
            w = getattr(w, 'master', None)
        return False

    def _album_drag_hover_target(self, x_root: int, y_root: int
                                 ) -> "tuple[int | None, str]":
        """Return (album_id, display_name) of the destination under the cursor,
        or (None, '') if the cursor is not over a valid drop zone.
        Checks both panels so same-side drops are also supported."""
        widget = self.root.winfo_containing(x_root, y_root)
        if widget is None:
            return None, ''

        for panel in (self._source_panel, self._target_panel):
            # Dropped on a thumbnail canvas / grid → move into that panel's shown album
            if (self._widget_is_under(widget, panel.canvas) or
                    self._widget_is_under(widget, panel.grid_frame)):
                aid = panel.shown_album_id
                if aid is not None:
                    name = panel.tree_fullname_by_iid.get(str(aid), str(aid))
                    return aid, name
                return None, ''

            # Dropped on an album tree → move into the hovered row
            if self._widget_is_under(widget, panel.tree):
                xloc = x_root - panel.tree.winfo_rootx()
                yloc = y_root - panel.tree.winfo_rooty()
                iid  = panel.tree.identify_row(yloc)
                if iid:
                    try:
                        dst_id = int(iid)
                    except ValueError:
                        return None, ''
                    name = panel.tree_fullname_by_iid.get(iid, iid)
                    return dst_id, name

        return None, ''

    def _is_album_descendant(self, atw, ancestor_id: int,
                              candidate_id: int) -> bool:
        """Return True if candidate is the ancestor or one of its descendants."""
        if ancestor_id == candidate_id:
            return True
        iid = str(candidate_id)
        while iid:
            parent = atw._parent_iid_by_iid.get(iid, '')
            if parent == str(ancestor_id):
                return True
            iid = parent
        return False

    def _on_album_drag_start(self, panel: "ThumbnailPanel",
                             album_id: int, fullname: str,
                             x_root: int, y_root: int):
        if self._drag_window is not None:   # photo drag already in progress
            return
        self._album_drag_id       = album_id
        self._album_drag_fullname = fullname
        self._album_drag_src_panel = panel

        short = fullname.rsplit(' / ', 1)[-1]
        tip = tk.Toplevel(self.root)
        tip.wm_overrideredirect(True)
        tip.wm_attributes("-topmost", True)
        lbl = tk.Label(tip, text=f"Move album  \"{short}\"",
                       bg="#ffffc0", fg="#000000",
                       relief="solid", bd=1,
                       font=("TkDefaultFont", 9), padx=6, pady=3)
        lbl.pack()
        tip.wm_geometry(f"+{x_root + 14}+{y_root + 14}")
        self._album_drag_window = tip
        self._album_drag_label  = lbl

        self._album_drag_motion_id  = self.root.bind(
            "<Motion>", self._on_album_drag_motion, add=True)
        self._album_drag_release_id = self.root.bind(
            "<ButtonRelease-1>", self._on_album_drag_release, add=True)

    def _on_album_drag_motion(self, event):
        if self._album_drag_window is None:
            return
        x, y = event.x_root, event.y_root
        self._album_drag_window.wm_geometry(f"+{x + 14}+{y + 14}")
        dst_id, dst_name = self._album_drag_hover_target(x, y)
        short = self._album_drag_fullname.rsplit(' / ', 1)[-1]
        if dst_name:
            self._album_drag_label.config(
                text=f"Move album  \"{short}\"\n→  \"{dst_name}\"")
        else:
            self._album_drag_label.config(text=f"Move album  \"{short}\"")

    def _on_album_drag_release(self, event):
        if self._album_drag_window is None:
            return
        self._album_drag_window.destroy()
        self._album_drag_window = None
        self._album_drag_label  = None
        try:
            self.root.unbind("<Motion>", self._album_drag_motion_id)
            self.root.unbind("<ButtonRelease-1>", self._album_drag_release_id)
        except Exception:
            pass

        album_id  = self._album_drag_id
        fullname  = self._album_drag_fullname
        src_panel = self._album_drag_src_panel
        self._album_drag_id        = None
        self._album_drag_fullname  = ""
        self._album_drag_src_panel = None

        if album_id is None:
            return

        dst_id, dst_name = self._album_drag_hover_target(
            event.x_root, event.y_root)
        if dst_id is None:
            return

        # Validate: can't move album into itself or a descendant
        if self._is_album_descendant(src_panel.atw, album_id, dst_id):
            short = fullname.rsplit(' / ', 1)[-1]
            messagebox.showerror(
                "Invalid Move",
                f'Cannot move "{short}" into itself or one of its own sub-albums.',
                parent=self.root)
            return

        self._execute_album_move(album_id, fullname, dst_id, dst_name)

    def _execute_album_move(self, album_id: int, fullname: str,
                            dst_id: int, dst_name: str):
        short = fullname.rsplit(' / ', 1)[-1]
        if not messagebox.askyesno(
                "Move Album",
                f'Move album "{short}" to be a sub-album of "{dst_name}"?',
                parent=self.root):
            return

        if not self._confirm_upload_allowed(
                f'This would move the album "{short}" on Piwigo.'):
            self.set_status("Album move cancelled — uploading is turned off.")
            return

        dlg = tk.Toplevel(self.root)
        dlg.title("Moving album…")
        dlg.resizable(False, False)
        dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", lambda: None)
        ttk.Label(dlg, text=f'Moving "{short}"…', padding=(16, 12, 16, 8)).pack()
        bar = ttk.Progressbar(dlg, mode='indeterminate', length=280)
        bar.pack(padx=16, pady=(0, 12))
        bar.start(12)

        sop = self._begin_server_op(f'Moving album "{short}"')

        def worker():
            client = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get(
                        "rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                client.move_album(album_id, dst_id)
                AlbumHierarchy._fetch_and_save_hierarchy(client, lambda _: None)
                self.root.after(0, finish_ok)
            except Exception as exc:
                err = str(exc)
                self.root.after(0, lambda: finish_err(err))
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)

        def finish_ok():
            bar.stop(); dlg.grab_release(); dlg.destroy()
            self.set_status(f'Album "{short}" moved under "{dst_name}".')
            self._populate_source_hierarchy_tree()
            self._populate_hierarchy_tree()

        def finish_err(err):
            bar.stop(); dlg.grab_release(); dlg.destroy()
            messagebox.showerror("Move Failed", err, parent=self.root)
            self.set_status(f'Album move failed: {err}')

        threading.Thread(target=worker, daemon=True).start()

    # -----------------------------------------------------------------------
    # Undo last drag-and-drop operation
    # -----------------------------------------------------------------------
    def _undo_drag_drop(self, _event=None):
        if not self._move_undo_stack:
            self.set_status("Nothing to undo.")
            return
        if not self._confirm_upload_allowed(
                f"This would undo \"{self._move_undo_stack[-1]['description']}\" "
                "by putting those photos back in their albums on Piwigo."):
            self.set_status("Undo cancelled — uploading is turned off.")
            return
        record = self._move_undo_stack.pop()
        items  = record['items']
        desc   = record['description']
        total  = len(items)

        sop = self._begin_server_op(f"Undoing: {desc}")
        set_stage, advance, close_dlg = self._make_progress_dialog(
            title="Undoing…",
            heading=f"Undoing: {desc}",
            total=max(total, 1),
            on_cancel=sop.cancel.set)

        def worker():
            errors = []
            n_ok   = 0
            client = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                for i, item in enumerate(items):
                    if sop.cancel.is_set():
                        break
                    set_stage(f"Restoring: {item['name']}")
                    try:
                        client.set_image_categories(
                            item['image_id'], item['original_cats'])
                        n_ok += 1
                    except Exception as e:
                        errors.append(f"{item['name']}: {e}")
                    advance(i + 1)
            except Exception as e:
                errors.append(f"Connection error: {e}")
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)

            def finish():
                close_dlg()
                if errors:
                    messagebox.showerror("Undo Errors", "\n".join(errors), parent=self.root)
                self.set_status(
                    (f"Undo stopped: {desc} — " if sop.cancel.is_set()
                     else f"Undone: {desc} — ")
                    + f"{n_ok} of {total} restored"
                    + (f", {len(errors)} error(s)" if errors else "."))
                self._load_album_photos()
                if self.target_album_id is not None:
                    self._load_target_album_photos()

            self.root.after(0, finish)

        threading.Thread(target=worker, daemon=True).start()

    # -----------------------------------------------------------------------
    # Remove from album (RMB handler — both sides)
    # -----------------------------------------------------------------------
    def _remove_selection_from_album(self, side: str):
        """Remove all selected images on `side` from their album."""
        if side == 'left':
            ids    = set(self._source_panel.selected_ids)
            images = self._source_panel.album_images
        else:
            ids    = set(self._target_panel.selected_ids)
            images = self._target_panel.album_images
        if not ids:
            return
        batch = [d for d in images if d.get("id") in ids]
        # Defer so the menu can dismiss first
        self.root.after(50, lambda: self._remove_selection_confirm(batch, side))

    def _remove_selection_confirm(self, batch: list, side: str):
        album_name = self.current_album_name if side == 'left' else self.target_album_name
        album_id   = self.current_album_id   if side == 'left' else self.target_album_id
        n = len(batch)
        if not messagebox.askyesno(
                "Remove from Album",
                f'Remove {n} photo(s) from "{album_name}"?\n\n'
                "This only removes the album association — photos remain in Piwigo.",
                parent=self.root):
            return

        if not self._confirm_upload_allowed(
                f'This would take {n} photo(s) out of "{album_name}" on Piwigo.'):
            self.set_status("Remove cancelled — uploading is turned off.")
            return

        sop = self._begin_server_op(f"Removing {n} photo(s) from an album")
        set_stage, advance, close_dlg = self._make_progress_dialog(
            title="Removing…",
            heading=f"Removing {n} photo(s)",
            subheading=f'from  "{album_name}"',
            total=max(n, 1),
            on_cancel=sop.cancel.set)

        def worker():
            errors = []
            n_ok   = 0
            client = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                for i, d in enumerate(batch):
                    if sop.cancel.is_set():
                        break
                    iid  = d.get("id")
                    name = d.get("file") or d.get("name") or str(iid)
                    set_stage(f"Removing: {name}")
                    try:
                        info = client.get_image_info(iid)
                        current_cats = [int(c["id"]) for c in info.get("categories", [])]
                        new_cats = [c for c in current_cats if c != album_id]
                        if new_cats != current_cats:
                            client.set_image_categories(iid, new_cats)
                        n_ok += 1
                        self.root.after(0, lambda i=iid, nm=name: self._after_remove(i, nm, side))
                    except Exception as e:
                        errors.append(f"{name}: {e}")
                    advance(i + 1)
            except Exception as e:
                errors.append(f"Connection error: {e}")
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)

            def finish():
                close_dlg()
                if errors:
                    messagebox.showerror("Remove Errors", "\n".join(errors),
                                         parent=self.root)
                self.set_status(
                    ("Remove stopped: " if sop.cancel.is_set() else "Removed ")
                    + f"{n_ok} of {n} photo(s)"
                    + (f", {len(errors)} error(s)" if errors else "."))
            self.root.after(0, finish)

        self.set_status(f"Removing {n} photo(s)…")
        threading.Thread(target=worker, daemon=True).start()

    def _remove_from_album(self, image_id: int, img_dict: dict, side: str):
        # Defer so the RMB menu can fully dismiss before the dialog appears.
        self.root.after(50, lambda: self._remove_from_album_confirm(image_id, img_dict, side))

    def _remove_from_album_confirm(self, image_id: int, img_dict: dict, side: str):
        album_id   = self.current_album_id   if side == 'left' else self.target_album_id
        album_name = self.current_album_name if side == 'left' else self.target_album_name
        name = img_dict.get("file") or img_dict.get("name") or str(image_id)
        if not messagebox.askyesno(
                "Remove from Album",
                f'Remove "{name}" from "{album_name}"?\n\n'
                "This only removes the album association — the photo remains in Piwigo.",
                parent=self.root):
            return

        if not self._confirm_upload_allowed(
                f'This would take "{name}" out of "{album_name}" on Piwigo.'):
            self.set_status("Remove cancelled — uploading is turned off.")
            return

        sop = self._begin_server_op(f'Removing "{name}" from an album')

        def worker():
            client = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=creds.get("verify_ssl", True),
                    rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                info = client.get_image_info(image_id)
                current_cats = [int(c["id"]) for c in info.get("categories", [])]
                new_cats = [c for c in current_cats if c != album_id]
                if new_cats != current_cats:
                    client.set_image_categories(image_id, new_cats)
                self.root.after(0, lambda: self._after_remove(image_id, name, side))
            except Exception as e:
                self.root.after(0, lambda: messagebox.showerror(
                    "Remove Failed", str(e), parent=self.root))
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)

        # One photo is a single call -- no progress dialog, but it is registered
        # so that quitting mid-flight still warns
        self.set_status(f'Removing "{name}"…')
        threading.Thread(target=worker, daemon=True).start()

    def _after_remove(self, image_id: int, name: str, side: str):
        panel = self._source_panel if side == 'left' else self._target_panel
        cell = panel.cell_by_id.pop(image_id, None)
        if cell:
            panel.thumb_cells = [c for c in panel.thumb_cells if c != cell]
            cell.destroy()
        panel.selected_ids.discard(image_id)
        panel.album_images = [d for d in panel.album_images if d.get("id") != image_id]
        panel.reflow()

        # Update the panel count label
        n = len(panel.album_images)
        count_var = (self.thumb_count_var if panel is self._source_panel
                     else self.target_thumb_count_var)
        count_var.set(f"{n} photo{'s' if n != 1 else ''}")

        # Update tree counts in both panels
        album_id = panel.shown_album_id
        if album_id is not None:
            for p in (self._source_panel, self._target_panel):
                self._adjust_tree_count(p.tree, album_id, -1)

        self.set_status(f'Removed "{name}" from album.')

    # -----------------------------------------------------------------------
    # Thumbnail click → load photo in editor
    # -----------------------------------------------------------------------
    def _on_thumb_click(self, img_dict: dict) -> bool:
        """Start loading a photo into the editor.  True if a fetch was started,
        so that a caller showing a wait cursor knows whether to expect it to be
        taken off again when the photo lands."""
        self._save_current_custom_fields()
        name = img_dict.get("name") or img_dict.get("file") or "unknown"
        # The original first: an edit is saved by sending this image back in
        # place of the original, so editing a derivative would downsize the
        # photo.  About 300 KB and 0.06 s dearer than the medium derivative.
        url = img_dict.get("element_url") or ""
        if not url:
            url = _pick_derivative_url(img_dict, VIEWER_FALLBACK_SIZES)
        if not url:
            self.set_status("No URL available for this photo.")
            return False
        # In SS review mode the name is held at "Loading…" (set by _show_ss_record)
        # until the image itself is on screen, so the editor side stays wholly blank
        if self._mode != MODE_REVIEW:
            self.photo_label_var.set(name)
        self.photo_dim_var.set("")
        self.url_var.set(url)
        self.set_status(f"Loading \"{name}\"…")
        # The photo the editor now waits for: any other that lands meanwhile
        # was asked for earlier, and has been superseded
        self._editor_load_id = img_dict.get("id")
        if self._mode != MODE_REVIEW:
            self._ss_set_busy(True)     # Review put its own on, earlier
        threading.Thread(
            target=self._worker_fetch_full,
            args=(url, img_dict),
            daemon=True).start()
        return True

    def _worker_fetch_full(self, url: str, img_dict: dict):
        if not PIL_AVAILABLE or not REQUESTS_AVAILABLE:
            self.root.after(0, lambda: self._photo_load_finished(img_dict))
            return
        try:
            creds  = _store.load_credentials()
            params = _store.load_op_params()
            verify = creds.get("verify_ssl", True)

            # Fetch full image metadata (includes author, tags, etc.)
            rich_dict = dict(img_dict)
            client = None
            try:
                client = AlbumHierarchy.PiwigoClient(
                    creds["url"], creds["username"], creds["password"],
                    verify_ssl=verify,
                    rate_limit_calls_per_second=params.get("rate_limit_calls_per_second", 2.0))
                client.login(creds["username"], creds["password"])
                info = client.get_image_info(img_dict["id"])
                rich_dict.update(info)
            except Exception as e:
                logger.warning(f"Could not fetch full image info for {img_dict.get('id')}: {e}")
            finally:
                if client is not None:
                    _logout(client)

            with warnings.catch_warnings():
                if not verify:
                    warnings.simplefilter("ignore", urllib3.exceptions.InsecureRequestWarning)
                resp = requests.get(url, verify=verify, timeout=30)
                resp.raise_for_status()
            original = resp.content
            pil = Image.open(BytesIO(original))
            pil.load()
            self.root.after(0, lambda: self._on_photo_loaded(pil, rich_dict, original))
        except Exception as e:
            logger.exception(f"Failed to load {url}")
            name = img_dict.get("name") or img_dict.get("file") or "unknown"
            def _failed(name=name, e=e):
                if img_dict.get("id") != self._editor_load_id:
                    return              # superseded: the editor waits for another
                # Never leave the name stuck at "Loading…", nor the wait cursor
                # spinning on, when the photo is not going to arrive
                self._photo_load_finished(img_dict)
                self._editor_load_id = None
                self.photo_label_var.set(name)
                self.set_status(f"Error loading \"{name}\": {e}")
            self.root.after(0, _failed)

    def _photo_load_finished(self, img_dict: dict):
        """A photo has arrived, or failed to: take the wait cursor off.

        Only for the photo the review is actually waiting for.  Stepping on
        quickly leaves an earlier load still in flight, and when it lands late
        it must not take the cursor off while the newer one is still fetching.
        """
        if self._mode != MODE_REVIEW:
            if img_dict.get("id") == self._editor_load_id:
                self._ss_set_busy(False)
            return
        group = self._ss_group
        if group and img_dict.get("id") != group[0].get("photo id"):
            return
        self._ss_set_busy(False)

    def _on_photo_loaded(self, pil: "Image.Image", img_dict: dict,
                         original: bytes = b""):
        """Called on the main thread once the full image has been downloaded."""
        # Clicking on to another photo leaves this one's fetch running, and it
        # can land after the other's: it must not take the editor over
        if img_dict.get("id") != self._editor_load_id:
            return
        self._photo_load_finished(img_dict)
        self._editor_load_id = None
        name = img_dict.get("name") or img_dict.get("file") or "unknown"
        self._viewer_image       = pil
        # Kept now, because it is gone by the time it is needed: rotating,
        # cropping and restoring all return a new image, and none of them
        # carries the EXIF block along.  The bytes go with it, so that a
        # backup can be the file that was on Piwigo rather than a re-encode.
        self._orig_exif          = pil.info.get("exif", b"")
        self._orig_bytes         = original
        self._current_image_dict = img_dict
        self._photo_edited       = False
        self._edit_history.clear()
        self._set_restoration_base()
        self._clear_crop_rect()
        self.photo_label_var.set(name)
        self.photo_dim_var.set(
            f"{pil.width} \u00d7 {pil.height} px  |  {pil.mode}")
        self._display_photo()
        self._exif_data = {}   # reset so previous photo's values don't bleed in
        self._load_iptc_from_image(pil)
        self._load_custom_fields(img_dict.get("id"))
        self._load_piwigo_metadata(img_dict)
        self._validate_date_field()
        self._validate_caption_field()
        self.upload_photo_btn.config(state="normal")
        self.rotate_right_btn.config(state="normal")
        self.rotate_left_btn.config(state="normal")
        self.rotate_180_btn.config(state="normal")
        self.revert_btn.config(state="normal")
        # Did we get the whole photo?  Piwigo reports the original's size in the
        # info dict, so this is free.  Recorded at load because a later crop
        # legitimately makes the image smaller than the original.
        try:
            ow, oh = int(img_dict.get("width") or 0), int(img_dict.get("height") or 0)
        except (TypeError, ValueError):
            ow = oh = 0
        self._loaded_full_size = (not (ow and oh)
                                  or (pil.width >= ow and pil.height >= oh))
        if not self._loaded_full_size:
            logger.warning(f"Editor holding {pil.width}x{pil.height} of a "
                           f"{ow}x{oh} original for image {img_dict.get('id')}")
        # Remember the fields as loaded, so an upload that changes nothing can
        # be recognised and queried
        self._loaded_fields = self._editor_field_values()
        self.set_status(f"Loaded: {name}")

    # ── Editing the photo in another program ────────────────────────────────
    def _on_photo_context_menu(self, event):
        """Right button on the photo."""
        if self._viewer_image is None:
            return
        menu = tk.Menu(self.canvas, tearoff=0)
        menu.add_command(label="Use external image editor…",
                         command=self._choose_external_editor)
        last = self._last_external_editor()
        if last:
            menu.add_command(label=f"Edit in {_editor_label(last)}  (Ctrl+I)",
                             command=lambda p=last: self._run_external_edit(p))
        menu.tk_popup(event.x_root, event.y_root)

    def _external_editors(self) -> list:
        """The tools on offer.  Seeded once from whatever is installed, so the
        first use is not an empty list."""
        params = _store.load_op_params()
        if EXTERNAL_EDITORS_KEY in params:
            return [str(p) for p in params.get(EXTERNAL_EDITORS_KEY) or []]
        found = _discover_external_editors()
        if found:
            _store.set_op_param(EXTERNAL_EDITORS_KEY, found)
        return found

    def _save_external_editors(self, tools: list):
        _store.set_op_param(EXTERNAL_EDITORS_KEY, list(tools))

    def _last_external_editor(self) -> str:
        """The tool used last, if it is still there to be used."""
        last = str(_store.load_op_params().get(EXTERNAL_EDITOR_LAST, "") or "")
        if last == WINDOWS_DEFAULT:
            return last                     # always available; nothing to find
        return last if last and os.path.isfile(last) else ""

    def _remember_state(self, key: str, value):
        """Keep something small in the state file now rather than at exit: a
        box ticked to stop a message should stay ticked even if the program
        does not close tidily."""
        self._state[key] = value
        try:
            self._capture_window_state(self._state)
            _save_state(self._state)
        except Exception as e:
            logger.warning(f"Could not save {key}: {e}")

    def _open_in_irfanview(self):
        """Ctrl+I: straight to the tool used last, or the list if there is
        not one yet."""
        if self._viewer_image is None:
            self.set_status("No photo to edit.")
            return
        last = self._last_external_editor()
        if last:
            self._run_external_edit(last)
        else:
            self._choose_external_editor()

    def _choose_external_editor(self):
        """The list of tools, and the ways to change it.

        The list is managed here rather than in the Settings window: every
        setting there is one value on one line, and this is neither.
        """
        if self._viewer_image is None:
            self.set_status("No photo to edit.")
            return
        # Windows' own choice is always on offer and is not the user's to
        # remove: there is no path to keep, only the file association.
        tools = [WINDOWS_DEFAULT] + self._external_editors()

        dlg = tk.Toplevel(self.root)
        dlg.title("External Image Editor")
        dlg.transient(self.root)
        dlg.grab_set()
        body = ttk.Frame(dlg, padding=(14, 12, 14, 8))
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f'Edit "{self._photo_label()}" in:').pack(anchor="w")

        listbox = tk.Listbox(body, height=6, width=52, exportselection=False)
        listbox.pack(fill="both", expand=True, pady=(6, 2))
        ttk.Label(body, foreground="gray", font=("TkDefaultFont", 8),
                  wraplength=380, justify="left",
                  text="The photo goes out at full size, with any editing done "
                       "here already applied.  Save it in the other program and "
                       "the changes come back.").pack(anchor="w", pady=(0, 6))

        def refill(select=0):
            listbox.delete(0, "end")
            for path in tools:
                if path == WINDOWS_DEFAULT:
                    listbox.insert("end", "Windows default      "
                                          "whatever Windows opens a .png with")
                    continue
                gone = "" if os.path.isfile(path) else "   (not found)"
                listbox.insert("end", f"{_editor_label(path)}{gone}      {path}")
            if tools:
                listbox.selection_set(min(select, len(tools) - 1))

        def chosen() -> str:
            picked = listbox.curselection()
            return tools[picked[0]] if picked else ""

        def open_it(_event=None):
            path = chosen()
            if not path:
                return
            dlg.destroy()
            self._run_external_edit(path)

        def find_one():
            path = filedialog.askopenfilename(
                parent=dlg, title="Find an image editor",
                filetypes=[("Programs", "*.exe"), ("All files", "*.*")])
            if not path:
                return
            path = str(Path(path).resolve())
            if path not in tools:
                tools.append(path)
                self._save_external_editors(tools[1:])   # not Windows' own
            refill(tools.index(path))
            open_it()

        def remove_one():
            path = chosen()
            if not path:
                return
            if path == WINDOWS_DEFAULT:
                messagebox.showinfo(
                    "Always Available",
                    "Windows' own choice of program is not something "
                    "PhotosEditor keeps, so there is nothing to remove.",
                    parent=dlg)
                return
            where = tools.index(path)
            tools.remove(path)
            self._save_external_editors(tools[1:])
            refill(max(where - 1, 0))

        listbox.bind("<Double-Button-1>", open_it)

        # The way back, for anyone who has turned the reminder off
        remind = tk.BooleanVar(value=not self._state.get(HINT_BEFORE_KEY, False))
        ttk.Checkbutton(
            body, variable=remind, text="Show the reminder before opening",
            command=lambda: self._remember_state(HINT_BEFORE_KEY,
                                                 not remind.get())).pack(anchor="w")

        buttons = ttk.Frame(dlg, padding=(14, 0, 14, 12))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Cancel", command=dlg.destroy).pack(side="right")
        ttk.Button(buttons, text="Open", command=open_it).pack(side="right", padx=(0, 8))
        ttk.Button(buttons, text="Remove", command=remove_one).pack(side="left")
        ttk.Button(buttons, text="Find another tool…",
                   command=find_one).pack(side="left", padx=(8, 0))
        refill(max(tools.index(self._last_external_editor()), 0)
               if self._last_external_editor() in tools else 0)
        dlg.update_idletasks()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        dlg.geometry(f"+{rx + (rw - dlg.winfo_reqwidth())//2}"
                     f"+{max(ry + (rh - dlg.winfo_reqheight())//2, 0)}")

    def _run_external_edit(self, exe: str):
        """Hand the photo to another program and wait for it to come back.

        PhotosEditor is held on a modal dialog for the duration.  That is what
        makes "saved" and "closed without saving" mean anything: without it,
        moving to another photo mid-edit has no good answer.  Work already in
        flight to Piwigo carries on -- the dialog stops new actions, not the
        program.
        """
        if self._viewer_image is None:
            return
        if exe != WINDOWS_DEFAULT and not os.path.isfile(exe):
            messagebox.showerror(
                "Editor Not Found",
                f"{_editor_label(exe)} is no longer at\n{exe}\n\n"
                "Use Remove in the list to take it out.", parent=self.root)
            return
        if not self._external_edit_reminder(exe):
            return

        folder = Path(tempfile.mkdtemp(prefix="PE-edit-"))
        try:
            handed_over = _export_for_external_edit(
                self._viewer_image, folder,
                _real_photo_filename(self._current_image_dict or {}, None))
        except Exception as e:
            shutil.rmtree(folder, ignore_errors=True)
            messagebox.showerror("Could Not Export",
                                 f"The photo could not be written out:\n\n{e}",
                                 parent=self.root)
            return

        before = _file_fingerprint(handed_over)
        try:
            if exe == WINDOWS_DEFAULT:
                # Windows picks the program and tells us nothing about it, so
                # there is no process to watch -- the Done button is all there is
                os.startfile(str(handed_over))
                process = None
            else:
                process = subprocess.Popen([exe, str(handed_over)])
        except Exception as e:
            shutil.rmtree(folder, ignore_errors=True)
            messagebox.showerror("Could Not Start",
                                 f"{_editor_label(exe)} would not start:\n\n{e}",
                                 parent=self.root)
            return
        _store.set_op_param(EXTERNAL_EDITOR_LAST, exe)

        try:
            if self._wait_for_external_edit(exe, handed_over, before, process):
                self._apply_external_edit(handed_over, exe)
        finally:
            # Nothing is kept: the copy that matters is the one Photo Backups
            # takes when the edit is uploaded.
            self._forget_edit_folder(folder)

    def _forget_edit_folder(self, folder: "Path", tries: int = 0):
        """Take the handed-over file away again.

        Not always at the first attempt: pressing Done does not close the other
        program, and Windows will not delete a file it still has open.  So this
        comes back a few times before giving up, rather than leaving a
        PE-edit-... folder in the temp directory for good.
        """
        if not folder.exists():
            return
        try:
            shutil.rmtree(folder)
            return
        except OSError:
            pass
        if tries < 10:
            self.root.after(3000, lambda: self._forget_edit_folder(folder, tries + 1))
        else:
            logger.warning(f"Could not remove {folder}: something still has it open")

    def _external_edit_reminder(self, exe: str) -> bool:
        """Say what is about to happen, and what to do to finish.

        True to go ahead.  The whole round trip turns on saving over the file
        that is handed across, and that is not obvious from inside the other
        program -- so it is said once, beforehand, until the user says they
        have it.
        """
        if self._state.get(HINT_BEFORE_KEY, False):
            return True
        name = _editor_label(exe)
        dlg = tk.Toplevel(self.root)
        dlg.title(f"Opening {name}")
        dlg.transient(self.root)
        dlg.grab_set()
        body = ttk.Frame(dlg, padding=(16, 14, 16, 8))
        body.pack(fill="both", expand=True)
        ttk.Label(body, font=("TkDefaultFont", 10, "bold"), wraplength=430,
                  justify="left",
                  text=f'{name} is about to open, so that you can edit '
                       f'"{self._photo_label()}".').pack(anchor="w")
        ttk.Label(body, text="When you have finished:", foreground="#555555"
                  ).pack(anchor="w", pady=(10, 2))
        ttk.Label(body, wraplength=430, justify="left",
                  text=_editor_instructions(exe)).pack(anchor="w", padx=(12, 0))
        ttk.Label(body, foreground="gray", font=("TkDefaultFont", 8),
                  wraplength=430, justify="left",
                  text="PhotosEditor waits while you work, and asks you when "
                       "you are done.").pack(anchor="w", pady=(10, 0))

        hide = tk.BooleanVar(value=False)
        ttk.Checkbutton(body, variable=hide,
                        text="Check here to hide this message").pack(
                            anchor="w", pady=(10, 0))

        going = {"on": False}

        def go():
            going["on"] = True
            if hide.get():
                self._remember_state(HINT_BEFORE_KEY, True)
            dlg.destroy()

        buttons = ttk.Frame(dlg, padding=(16, 4, 16, 14))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Cancel", command=dlg.destroy).pack(side="right")
        go_btn = ttk.Button(buttons, text="Continue", command=go)
        go_btn.pack(side="right", padx=(0, 8))
        go_btn.focus_set()
        dlg.bind("<Return>", lambda e: go())
        self._centre_on_main(dlg)
        dlg.wait_window()
        return going["on"]

    def _external_edit_finished(self, exe: str):
        """What happened, and what is left to do about it."""
        if self._state.get(HINT_AFTER_KEY, False):
            return
        dlg = tk.Toplevel(self.root)
        dlg.title("Changes Brought Back")
        dlg.transient(self.root)
        dlg.grab_set()
        body = ttk.Frame(dlg, padding=(16, 14, 16, 8))
        body.pack(fill="both", expand=True)
        ttk.Label(body, font=("TkDefaultFont", 10, "bold"), wraplength=430,
                  justify="left",
                  text="The photo here is now the one you saved in "
                       f"{_editor_label(exe)}.").pack(anchor="w")
        ttk.Label(body, wraplength=430, justify="left", foreground="#555555",
                  text="Nothing has gone to Piwigo yet — press Upload when "
                       "you are ready.\n\nCtrl+Z puts the earlier photo back, "
                       "and a copy of what is on Piwigo is kept in Photo "
                       "Backups when you do upload.").pack(anchor="w", pady=(8, 0))

        hide = tk.BooleanVar(value=False)
        ttk.Checkbutton(body, variable=hide,
                        text="Check here to hide this message").pack(
                            anchor="w", pady=(10, 0))

        def close():
            if hide.get():
                self._remember_state(HINT_AFTER_KEY, True)
            dlg.destroy()

        buttons = ttk.Frame(dlg, padding=(16, 4, 16, 14))
        buttons.pack(fill="x")
        ok = ttk.Button(buttons, text="OK", command=close)
        ok.pack(side="right")
        ok.focus_set()
        dlg.bind("<Return>", lambda e: close())
        dlg.protocol("WM_DELETE_WINDOW", close)
        self._centre_on_main(dlg)
        dlg.wait_window()

    def _centre_on_main(self, dlg: tk.Toplevel):
        dlg.update_idletasks()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        dlg.geometry(f"+{rx + (rw - dlg.winfo_reqwidth())//2}"
                     f"+{max(ry + (rh - dlg.winfo_reqheight())//2, 0)}")

    def _wait_for_external_edit(self, exe: str, path: "Path", before: tuple,
                                process) -> bool:
        """Hold PhotosEditor while the other program has the photo.

        True if the changes are to be brought back.

        Nothing here mentions the program's process, and that is deliberate.
        A good many Windows editors hand the file to a copy of themselves that
        is already running and exit at once, so PhotosEditor watching the
        process it launched would announce "Photoshop is no longer running"
        while Photoshop sat there with the photo open.  What can honestly be
        reported is the file: saved, or not saved yet.

        The button is what settles it; an exit only settles it when the file
        was saved as well.
        """
        name = _editor_label(exe)
        dlg = tk.Toplevel(self.root)
        dlg.title(f"Editing in {name}")
        dlg.transient(self.root)
        dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", lambda: None)   # the buttons, or nothing

        body = ttk.Frame(dlg, padding=(16, 14, 16, 8))
        body.pack(fill="both", expand=True)
        ttk.Label(body, text=f'"{self._photo_label()}" is open in {name}.',
                  font=("TkDefaultFont", 10, "bold")).pack(anchor="w")
        state_var = tk.StringVar(value="Nothing saved yet.")
        ttk.Label(body, textvariable=state_var, foreground="gray").pack(
            anchor="w", pady=(6, 0))
        ttk.Label(body, text="When you have finished:", foreground="#555555"
                  ).pack(anchor="w", pady=(10, 2))
        ttk.Label(body, wraplength=420, justify="left",
                  text=_editor_instructions(exe)).pack(anchor="w", padx=(12, 0))
        ttk.Label(body, wraplength=420, justify="left", foreground="#555555",
                  font=("TkDefaultFont", 8),
                  text="Then press Done, and the photo here is replaced by what "
                       "you saved.  Saving under a different name is not seen "
                       "— it is this file that comes back.").pack(
                           anchor="w", pady=(8, 0))

        answer = {"bring_back": False}

        def saved_now() -> bool:
            return _file_fingerprint(path) != before

        def done():
            answer["bring_back"] = saved_now()
            if not answer["bring_back"]:
                self.set_status(f"{name} saved nothing — the photo is unchanged.")
            dlg.destroy()

        def cancel():
            if saved_now() and not messagebox.askyesno(
                    "Discard the External Edit?",
                    f"{name} saved changes to this photo.\n\n"
                    "Cancelling throws them away and leaves the photo here as "
                    "it was.\n\nDiscard them?", icon="warning", parent=dlg):
                return
            answer["bring_back"] = False
            self.set_status("External edit cancelled — the photo is unchanged.")
            dlg.destroy()

        buttons = ttk.Frame(dlg, padding=(16, 4, 16, 14))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Cancel", command=cancel).pack(side="right")
        done_btn = ttk.Button(buttons, text="Done", command=done)
        done_btn.pack(side="right", padx=(0, 8))
        done_btn.focus_set()

        def watch():
            if not dlg.winfo_exists():
                return
            if saved_now():
                state_var.set(f"Saved at {datetime.now():%H:%M} — press Done to "
                              "bring the changes back.")
                # An editor that saved and then closed has plainly finished
                if process is not None and process.poll() is not None:
                    done()
                    return
            dlg.after(500, watch)

        self._centre_on_main(dlg)
        watch()
        dlg.wait_window()
        return answer["bring_back"]

    def _apply_external_edit(self, path: "Path", exe: str):
        """Put what came back on the easel, as an edit like any other."""
        try:
            with Image.open(path) as returned:
                returned.load()
                edited = returned.convert("RGB")
        except Exception as e:
            messagebox.showerror(
                "Could Not Read It Back",
                f"What {_editor_label(exe)} saved could not be opened:\n\n{e}\n\n"
                "The photo here is unchanged.", parent=self.root)
            return
        was = self._viewer_image
        self._edit_history.append(was.copy())
        self.undo_btn.config(state="normal")
        self._viewer_image = edited
        self._photo_edited = True
        self.photo_dim_var.set(f"{edited.width} × {edited.height} px"
                               f"  |  {edited.mode}")
        self._set_restoration_base()
        self._clear_crop_rect()
        self._display_photo()
        resized = ("" if (edited.width, edited.height) == (was.width, was.height)
                   else f" — now {edited.width} × {edited.height}")
        self.set_status(f"Edited in {_editor_label(exe)}{resized}.  "
                        "Upload to put it on Piwigo.")
        self._external_edit_finished(exe)

    @staticmethod
    def _fit_within_pixels(w: int, h: int, max_pixels: int) -> tuple:
        """The largest w×h-shaped size whose pixel count fits max_pixels."""
        scale = (max_pixels / (w * h)) ** 0.5
        return (max(1, int(w * scale)), max(1, int(h * scale)))

    def _ask_oversize_upload(self, w: int, h: int, max_pixels: int) -> tuple:
        """Photo is over the upload pixel limit: cancel, reduce, or send as is?

        Returns (choice, resize_to) where choice is 'cancel', 'reduce' or
        'full', and resize_to is the (w, h) to resize to for 'reduce', else None.
        """
        tw, th = self._fit_within_pixels(w, h, max_pixels)
        result = {'choice': 'cancel', 'size': None}

        dlg = tk.Toplevel(self.root)
        dlg.title("Photo Is Larger Than the Upload Limit")
        dlg.resizable(False, False)
        dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", lambda: dlg.destroy())   # = cancel

        body = ttk.Frame(dlg, padding=(18, 14, 18, 6))
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="This photo is larger than the upload limit.",
                  font=("TkDefaultFont", 10, "bold")).pack(anchor="w")
        ttk.Label(body, justify="left", padding=(0, 8, 0, 0),
                  text=(f"Photo:  {w:,} × {h:,}  ({w * h / 1_000_000:.1f} megapixels)\n"
                        f"Limit:  {max_pixels / 1_000_000:.1f} megapixels"
                        f"  ({tw:,} × {th:,} at this shape)")).pack(anchor="w")

        def choose(choice, size=None):
            result['choice'], result['size'] = choice, size
            dlg.destroy()

        btns = ttk.Frame(dlg, padding=(18, 4, 18, 14))
        btns.pack(fill="x")
        ttk.Button(btns, text="Cancel upload",
                   command=lambda: choose('cancel')).pack(side="left")
        ttk.Button(btns, text=f"Reduce to {tw:,} × {th:,}",
                   command=lambda: choose('reduce', (tw, th))).pack(side="left", padx=8)
        ttk.Button(btns, text="Upload at full size",
                   command=lambda: choose('full')).pack(side="left")

        dlg.bind("<Escape>", lambda e: choose('cancel'))
        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        dlg.geometry(f"+{rx + (rw - dw) // 2}+{ry + (rh - dh) // 2}")
        dlg.wait_window()
        return result['choice'], result['size']

    def _upload_current_photo(self):
        """Upload the current (possibly edited) photo back to Piwigo."""
        if self._viewer_image is None or self._current_image_dict is None:
            self.set_status("No photo loaded.")
            return

        img_dict = self._current_image_dict
        image_id = img_dict.get("id")
        fname    = _real_photo_filename(img_dict, image_id)

        if not self._confirm_upload_allowed(
                f'This would upload "{self._photo_label()}" and its details to Piwigo.'):
            # Pressing Upload and being told no is an answer about this work, not
            # a postponement of it: settle it here, exactly as a real upload
            # would, so that moving to the next photo does not ask about it again.
            self._work_settled()
            self.set_status("Upload cancelled — uploading is turned off, "
                            "and the changes have been dropped.")
            return

        # Uploading an untouched photo re-encodes it and rewrites its metadata for
        # no gain, so make sure that is really what was meant.  (Only for a photo
        # that came from Piwigo -- a new one has nothing to compare against.)
        if (image_id is not None and not self._photo_edited and self._loaded_fields
                and self._editor_field_values() == self._loaded_fields):
            if not messagebox.askyesno(
                    "Nothing Changed",
                    f'Nothing has been changed on "{fname}" -- the photo has not '
                    "been edited and no field has been altered.\n\n"
                    "Upload it to Piwigo anyway?",
                    icon="question", parent=self.root):
                self.set_status("Upload cancelled -- nothing had been changed.")
                return

        # Reviewing SS comments, the main window's album selection has nothing to
        # do with the photo on screen, so upload into an album the photo is
        # already in rather than filing it somewhere unrelated.
        upload_album_id   = self.current_album_id
        upload_album_name = self.current_album_name
        if self._mode == MODE_REVIEW:
            cats = img_dict.get("categories") or []
            if cats and cats[0].get("id") is not None:
                upload_album_id   = int(cats[0]["id"])
                upload_album_name = cats[0].get("name") or str(upload_album_id)
        if upload_album_id is None:
            messagebox.showerror("No Album", "No source album is selected.", parent=self.root)
            return

        # Gather metadata from custom fields
        author       = self.custom_vars['photo_source'].get().strip()
        comment      = self.custom_vars['comments'].get('1.0', 'end').strip()
        raw_tags     = self.custom_vars['tags'].get()
        tags         = ', '.join(t for t in (t.strip() for t in raw_tags.split(',')) if t)
        raw_date     = self.custom_vars['date_of_photo'].get().strip()
        date_creation = ''
        if raw_date:
            parsed = self._parse_date(raw_date)
            if parsed:
                date_creation = parsed.strftime('%Y-%m-%d %H:%M:%S')

        # Was the picture itself changed, or only the words about it?  Rotate,
        # crop and the restoration sliders all set _photo_edited; typing in the
        # fields does not.  Sending the file back replaces the original on
        # Piwigo with what the editor is holding -- which is a *derivative*, so
        # for an unedited photo that would trade the original away for nothing.
        pixels_edited = self._photo_edited
        metadata_only = (image_id is not None and not pixels_edited)

        # Belt and braces for PE-1: the editor loads the original, so this should
        # never fire -- but if it ever holds only a derivative (no element_url,
        # say) then sending it back would replace the original with a smaller
        # copy.  Say so rather than doing it quietly.
        if pixels_edited and image_id is not None and not self._loaded_full_size:
            ow, oh = img_dict.get("width"), img_dict.get("height")
            vw, vh = self._viewer_image.size
            if not messagebox.askyesno(
                    "Photo Would Be Downsized",
                    f'Only a reduced copy of "{fname}" could be loaded '
                    f"({vw}×{vh}); the original on Piwigo is "
                    f"{ow}×{oh}.\n\nUploading now would replace the original "
                    "with the smaller copy, and the full-size photo would be "
                    "lost.\n\nUpload anyway?",
                    icon="warning", parent=self.root):
                self.set_status("Upload cancelled — only a reduced copy was loaded.")
                return

        # Over the configured pixel limit?  Ask rather than silently shrinking.
        # Decided here, on the main thread, before the worker starts.
        resize_to = None
        if not metadata_only:
            max_pixels = _store.load_op_params().get('max_upload_pixels')
            w, h = self._viewer_image.size
            if max_pixels and w * h > max_pixels:
                choice, resize_to = self._ask_oversize_upload(w, h, int(max_pixels))
                if choice == 'cancel':
                    self.set_status("Upload cancelled.")
                    return
        exif_out = self._exif_to_write()

        # About to overwrite the photo on Piwigo, which keeps no earlier copy:
        # put one aside first, or say why not and let the user decide.
        if pixels_edited and image_id is not None and not self._back_up_photo(fname):
            return

        # Progress dialog
        set_stage, _advance, close_dlg = self._make_progress_dialog(
            title="Saving…" if metadata_only else "Uploading…",
            heading=(f"Saving details of  {fname}" if metadata_only
                     else f"Uploading  {fname}"),
            subheading=("the photo itself is unchanged"
                        if metadata_only else f"to  \"{upload_album_name}\""),
            total=0,
            initial_stage="Preparing…",
            grab=True)

        # Snapshot the edited image now, before the thread starts
        pil_snapshot = self._viewer_image.copy()
        album_id     = upload_album_id
        sop = self._begin_server_op(
            f"Saving details of {fname}" if metadata_only else f"Uploading {fname}")

        def finish_ok(uploaded_file: bool):
            close_dlg()
            self._work_settled()
            if uploaded_file:
                self._refresh_current_thumbnail()
            self.set_status(f"Uploaded: {fname}" if uploaded_file
                            else f"Saved details of {fname} (photo not re-uploaded)")
            if self._mode == MODE_REVIEW:
                # Saving is the reviewer acting on the record: that settles it,
                # so mark it done and move on
                self._ss_mark_done()
            else:
                self._close_editor()

        def worker():
            temp_path = None
            client    = None
            try:
                creds  = _store.load_credentials()
                params = _store.load_op_params()

                if metadata_only:
                    client = AlbumHierarchy.PiwigoClient(
                        creds['url'], creds['username'], creds['password'],
                        verify_ssl=creds.get('verify_ssl', True),
                        rate_limit_calls_per_second=params.get('rate_limit_calls_per_second', 2.0))
                    set_stage("Logging in…")
                    client.login(creds['username'], creds['password'])
                    tag_names = [t.strip() for t in tags.split(',') if t.strip()]
                    set_stage("Matching tags…")
                    tag_ids = client.resolve_tag_ids(tag_names)
                    set_stage("Saving details…")
                    # "" clears a field, so pass every one the editor shows
                    client.set_image_info(
                        image_id,
                        author=author, comment=comment,
                        date_creation=date_creation, tag_ids=tag_ids)
                    set_stage("Done.")
                    self.root.after(0, lambda: finish_ok(uploaded_file=False))
                    return

                # Save the edited image to a temp file that still carries the
                # photo's own name: Piwigo stores the name of the file it is
                # sent, so uploading a tempfile-named one would rename the photo
                # on the server to something like "tmp2qfmcfwp.jpg".  A private
                # directory gives it the real name without risking a collision.
                set_stage("Saving edited image…")
                stem, ext = os.path.splitext(fname)
                suffix = ext if ext.lower() in ('.jpg', '.jpeg') else '.jpg'
                temp_dir  = tempfile.mkdtemp()
                temp_path = os.path.join(temp_dir,
                                         _sanitize_filename(stem) + suffix)
                img = pil_snapshot
                if img.mode not in ('RGB', 'L'):
                    img = img.convert('RGB')
                # Over the pixel limit, the choice was made before this thread
                # started -- resize_to is None unless the answer was to reduce
                if resize_to is not None:
                    img = img.resize(resize_to, Image.Resampling.LANCZOS)
                # A pixel edit has to re-encode, so this is the archive master
                # being rewritten: 95 is the practical ceiling (PIL advises
                # against going higher, and the gain past it is slight against
                # a steep size rise).  subsampling=0 keeps full colour
                # resolution -- PIL would otherwise halve chroma at any quality.
                save_kw = dict(format='JPEG', quality=95, subsampling=0)
                if exif_out:
                    save_kw['exif'] = exif_out
                img.save(temp_path, **save_kw)

                client = AlbumHierarchy.PiwigoClient(
                    creds['url'], creds['username'], creds['password'],
                    verify_ssl=creds.get('verify_ssl', True),
                    rate_limit_calls_per_second=params.get('rate_limit_calls_per_second', 2.0))
                set_stage("Logging in…")
                client.login(creds['username'], creds['password'])
                set_stage(f"Uploading {fname}…")
                result = client.upload_image(
                    temp_path, album_id,
                    name=fname, author=author, comment=comment,
                    tags=tags, date_creation=date_creation,
                    image_id=image_id)
                new_image_id = int(result.get('image_id', image_id or 0))
                if params.get('sync_metadata', True):
                    set_stage("Syncing metadata…")
                    try:
                        client.sync_metadata(new_image_id)
                    except Exception as e:
                        logger.warning(f"syncMetadata failed (non-fatal): {e}")
                # Re-apply author/comment/date after sync_metadata, which may
                # have overwritten them by re-reading the (un-annotated) file.
                if author or comment or date_creation:
                    set_stage("Setting metadata…")
                    try:
                        client.set_image_metadata(
                            new_image_id,
                            author=author,
                            comment=comment,
                            date_creation=date_creation)
                    except Exception as e:
                        logger.warning(f"set_image_metadata failed (non-fatal): {e}")
                if params.get('refresh_representative', True):
                    set_stage("Refreshing album thumbnail…")
                    try:
                        client.refresh_representative(album_id)
                    except Exception as e:
                        logger.warning(f"refreshRepresentative failed (non-fatal): {e}")
                set_stage("Done.")

                self.root.after(0, lambda: finish_ok(uploaded_file=True))

            except Exception as e:
                logger.exception("Upload failed")
                def finish_err(msg=str(e)):
                    close_dlg()
                    messagebox.showerror("Upload Failed", msg, parent=self.root)
                    self.set_status(f"Upload failed: {msg}")
                self.root.after(0, finish_err)
            finally:
                if client is not None:
                    _logout(client)
                self._end_server_op(sop)
                if temp_path:
                    try:
                        shutil.rmtree(Path(temp_path).parent, ignore_errors=True)
                    except Exception:
                        pass

        threading.Thread(target=worker, daemon=True).start()

    def _refresh_current_thumbnail(self):
        """Regenerate thumbnails in both grids from the current editor image."""
        if self._viewer_image is None or self._current_image_dict is None:
            return
        image_id = self._current_image_dict.get("id")
        if image_id is None:
            return
        pil = self._viewer_image.copy()
        if pil.mode not in ("RGB", "RGBA"):
            pil = pil.convert("RGB")
        pil.thumbnail(self._thumb_size, Image.Resampling.LANCZOS)
        tk_img = ImageTk.PhotoImage(pil)
        self._source_panel.update_thumbnail(image_id, pil, tk_img)
        self._target_panel.update_thumbnail(image_id, pil, tk_img)

    def _revert_photo(self):
        """Reload the current photo from Piwigo, discarding unsaved edits."""
        if self._current_image_dict is None:
            return
        self._restore_generation += 1   # cancel any in-flight restoration worker
        self._on_thumb_click(self._current_image_dict)

    # -----------------------------------------------------------------------
    # Editing tools
    # -----------------------------------------------------------------------
    def _rotate_photo(self, degrees: int):
        """Rotate the viewer image clockwise by degrees (90, -90, or 180)."""
        if self._viewer_image is None:
            return
        self._edit_history.append(self._viewer_image.copy())
        self.undo_btn.config(state="normal")
        img = self._viewer_image
        if img.mode not in ("RGB", "RGBA"):
            img = img.convert("RGB")
        # PIL rotates counter-clockwise, so negate for clockwise behaviour
        self._viewer_image = img.rotate(-degrees, expand=True)
        self._photo_edited = True
        self.photo_dim_var.set(
            f"{self._viewer_image.width} \u00d7 {self._viewer_image.height} px"
            f"  |  {self._viewer_image.mode}")
        self._set_restoration_base()
        self._clear_crop_rect()
        self._display_photo()
        direction = "right" if degrees == 90 else ("left" if degrees == -90 else "180°")
        self.set_status(f"Rotated {direction}")

    def _undo_edit(self):
        """Revert the last rotate or crop operation."""
        if not self._edit_history:
            return
        self._viewer_image = self._edit_history.pop()
        self._set_restoration_base()
        self._clear_crop_rect()
        self._display_photo()
        if not self._edit_history:
            self.undo_btn.config(state="disabled")
            self._photo_edited = False
        self.set_status("Undo applied.")

    def _on_crop_start(self, event):
        """Begin a crop drag from anywhere on the canvas (start clamped to photo bounds at draw time)."""
        if self._photo_display_rect is None:
            self._crop_start = None
            return
        self._clear_crop_rect()
        self._crop_start = (event.x, event.y)

    def _on_crop_drag(self, event):
        if self._crop_start is None:
            return
        r = self._photo_display_rect
        if r is None:
            return
        px0, py0, px1, py1 = r
        # Clamp both endpoints so the box never extends beyond the photo.
        sx = max(px0, min(self._crop_start[0], px1))
        sy = max(py0, min(self._crop_start[1], py1))
        cx = max(px0, min(event.x, px1))
        cy = max(py0, min(event.y, py1))
        if self._crop_rect_id is not None:
            self.canvas.delete(self._crop_rect_id)
        self._crop_rect_id = self.canvas.create_rectangle(
            sx, sy, cx, cy, outline="red", width=2)

    def _on_crop_release(self, event):
        if self._crop_start is None:
            return
        r = self._photo_display_rect
        if r is None:
            return
        px0, py0, px1, py1 = r
        # Clamp both endpoints to photo bounds.
        sx = max(px0, min(self._crop_start[0], px1))
        sy = max(py0, min(self._crop_start[1], py1))
        cx = max(px0, min(event.x, px1))
        cy = max(py0, min(event.y, py1))
        self._crop_start = None
        # Discard tiny drag (< 4 px in either axis)
        if abs(cx - sx) < 4 or abs(cy - sy) < 4:
            self._clear_crop_rect()
            return
        # Redraw the final, normalised rectangle
        if self._crop_rect_id is not None:
            self.canvas.delete(self._crop_rect_id)
        self._crop_rect_id = self.canvas.create_rectangle(
            min(sx, cx), min(sy, cy), max(sx, cx), max(sy, cy),
            outline="red", width=2)
        self.crop_btn.config(state="normal")
        self.set_status("Crop region selected — click Crop to apply, Esc to cancel.")

    def _on_canvas_escape(self, _event=None):
        """Esc over the photo cancels a crop rectangle if one is up, and stops
        there.  With no crop pending it falls through to the window binding,
        which does what the Exit button does."""
        if self._crop_rect_id is None:
            return None
        self._clear_crop_rect()
        return "break"

    def _clear_crop_rect(self, _event=None):
        """Delete the on-canvas crop rectangle and reset drag state."""
        if self._crop_rect_id is not None:
            self.canvas.delete(self._crop_rect_id)
            self._crop_rect_id = None
        self._crop_start = None
        self.crop_btn.config(state="disabled")

    def _crop_photo(self):
        """Apply the current crop rectangle to the viewer image."""
        if self._viewer_image is None:
            self.set_status("No photo loaded.")
            return
        if self._crop_rect_id is None:
            self.set_status("Drag on the photo to select a crop region first.")
            return
        r = self._photo_display_rect
        if r is None:
            return
        coords = self.canvas.coords(self._crop_rect_id)
        if not coords or len(coords) < 4:
            return
        cx0, cy0, cx1, cy1 = [int(v) for v in coords]
        cx0, cx1 = min(cx0, cx1), max(cx0, cx1)
        cy0, cy1 = min(cy0, cy1), max(cy0, cy1)
        px0, py0, px1, py1 = r
        pw, ph = px1 - px0, py1 - py0
        iw, ih = self._viewer_image.size
        ix0 = max(0, int((cx0 - px0) / pw * iw))
        iy0 = max(0, int((cy0 - py0) / ph * ih))
        ix1 = min(iw, int((cx1 - px0) / pw * iw))
        iy1 = min(ih, int((cy1 - py0) / ph * ih))
        if ix1 <= ix0 or iy1 <= iy0:
            self.set_status("Crop region too small.")
            return
        self._edit_history.append(self._viewer_image.copy())
        self.undo_btn.config(state="normal")
        self._viewer_image = self._viewer_image.crop((ix0, iy0, ix1, iy1))
        self._photo_edited = True
        self._set_restoration_base()
        self._clear_crop_rect()
        self._display_photo()
        self.set_status(f"Cropped to {ix1 - ix0}\u00d7{iy1 - iy0} px")

    # -----------------------------------------------------------------------
    # Photo restoration  (OpenCV)
    # -----------------------------------------------------------------------
    def _on_restoration_change(self, *_):
        """Debounce: wait 120 ms after last slider move before processing."""
        if self._resetting_sliders:
            return
        if self._restore_after_id is not None:
            self.root.after_cancel(self._restore_after_id)
        self._restore_after_id = self.root.after(120, self._apply_restoration_bg)

    def _apply_restoration_bg(self):
        """Kick off restoration in a background thread."""
        self._restore_after_id = None
        if not PhotoRestoration.CV2_AVAILABLE or self._restoration_base is None:
            if not PhotoRestoration.CV2_AVAILABLE:
                self.set_status("opencv-python not installed — pip install opencv-python")
            return
        self._restore_generation += 1
        gen = self._restore_generation
        exposure = self._restore_exposure_var.get()
        contrast = self._restore_contrast_var.get()
        red_cast = self._restore_red_var.get()
        sharpen  = self._restore_sharpen_var.get()
        base     = self._restoration_base.copy()

        def worker():
            result = PhotoRestoration.opencv_restore(base, exposure, contrast, red_cast, sharpen)
            self.root.after(0, lambda: self._apply_restoration_result(result, gen))

        threading.Thread(target=worker, daemon=True).start()

    def _apply_restoration_result(self, result: "Image.Image", gen: int):
        """Called on main thread when the background worker finishes."""
        if gen != self._restore_generation:
            return   # stale — a newer slider move is already in flight
        self._viewer_image = result
        self._photo_edited = True
        self._display_photo()

    def _back_up_photo(self, filename: str) -> bool:
        """Keep the photo as it is now, before it is replaced on Piwigo.

        Piwigo keeps no earlier version: once the edited pixels are up, what
        was there is gone.  So a copy goes into "Photo Backups" beside the
        program's own files first.

        True to go ahead with the upload.  A backup that cannot be written is
        not a reason to refuse outright -- a full disk should not stop the
        work -- but it is a reason to ask, because it changes what the upload
        costs if it turns out to be a mistake.
        """
        folder = _SCRIPT_DIR / PHOTO_BACKUP_DIR
        if not self._orig_bytes:
            logger.warning(f"No downloaded copy of {filename} is held to back up")
            return self._upload_without_backup(
                filename, folder,
                "the photo as it was downloaded is no longer being held")
        try:
            path = _write_photo_backup(folder, filename, self._orig_bytes)
        except Exception as e:
            logger.warning(f"Could not back up {filename}: {e}", exc_info=True)
            return self._upload_without_backup(filename, folder, str(e))
        logger.info(f"Backed up {filename} to {path}")
        self.set_status(f'Backed up to "{path.name}" — uploading…')
        return True

    def _upload_without_backup(self, filename: str, folder: "Path",
                               why: str) -> bool:
        """No copy could be kept.  Whether to go ahead is the user's call."""
        return messagebox.askyesno(
            "No Backup Could Be Saved",
            f'A copy of "{filename}" could not be put in\n{folder}\n\n'
            f"{why}\n\nUploading will replace the photo on Piwigo, which keeps "
            "no earlier version, so the original would be gone.\n\n"
            "Upload anyway?", icon="warning", parent=self.root)

    def _exif_to_write(self) -> bytes:
        """The photo's own EXIF, ready to go into the edited file.

        Re-encoding a JPEG loses whatever the original carried -- the camera,
        the lens, the date it was taken -- unless it is handed back explicitly,
        and PhotosEditor was not handing it back.  A scan's date and the
        photographer's name are exactly what this archive is for.

        Orientation is the one tag that must not survive: the pixels are
        written the way they are on screen, rotation and all, so a viewer that
        turned them again by the old tag would have them sideways.
        """
        if not self._orig_exif:
            return b""
        try:
            exif = Image.Exif()
            exif.load(self._orig_exif)
            exif.pop(0x0112, None)              # Orientation
            return exif.tobytes()
        except Exception as e:
            # Better the original block, orientation and all, than none of it
            logger.warning(f"Could not rewrite EXIF, keeping it as it was: {e}")
            return self._orig_exif

    def _auto_colour(self):
        """Set Red cast from the photo, instead of judging it by eye.

        Only that one slider: a colour cast is something that can be measured,
        where exposure, contrast and sharpening are judgements about what the
        photo should look like.  The answer lands on the slider, so it can be
        seen, argued with and dragged somewhere else.
        """
        if self._restoration_base is None:
            self.set_status("No photo to measure.")
            return
        value = round(PhotoRestoration.grey_world_red_cast(self._restoration_base))
        self._restore_red_var.set(value)
        self._restore_val_vars["Red cast"].set(str(value))
        self._on_restoration_change()
        self.set_status(
            "Auto colour: no cast to correct." if value == 0 else
            f"Auto colour: red cast set to {value:+d} "
            f"({'cooler' if value > 0 else 'warmer'}).")

    def _reset_restoration(self):
        """Reset all restoration sliders and restore the base image."""
        if self._restore_after_id is not None:
            self.root.after_cancel(self._restore_after_id)
            self._restore_after_id = None
        self._restore_generation += 1   # cancel any in-flight worker
        self._resetting_sliders = True
        try:
            self._restore_exposure_var.set(0.0)
            self._restore_contrast_var.set(0.0)
            self._restore_red_var.set(0.0)
            self._restore_sharpen_var.set(0.0)
            for lbl, vv in self._restore_val_vars.items():
                vv.set("0")
        finally:
            self._resetting_sliders = False
        if self._restoration_base is not None:
            self._viewer_image = self._restoration_base.copy()
            self._display_photo()
        self.set_status("Restoration reverted.")

    def _set_restoration_base(self):
        """Snapshot the current viewer image as the new restoration baseline
        and reset all sliders.  Call this after any geometric edit or on load."""
        if self._restore_after_id is not None:
            self.root.after_cancel(self._restore_after_id)
            self._restore_after_id = None
        self._restore_generation += 1
        self._resetting_sliders = True
        try:
            self._restore_exposure_var.set(0.0)
            self._restore_contrast_var.set(0.0)
            self._restore_red_var.set(0.0)
            self._restore_sharpen_var.set(0.0)
            for vv in self._restore_val_vars.values():
                vv.set("0")
        finally:
            self._resetting_sliders = False
        if self._viewer_image is not None:
            self._restoration_base = self._viewer_image.copy()

    # -----------------------------------------------------------------------
    # Photo viewer (mirrors PhotosUploader._display_photo / _on_canvas_resize)
    # -----------------------------------------------------------------------
    def _display_photo(self):
        if self._viewer_image is None:
            return
        if not PIL_AVAILABLE:
            self.canvas.delete("all")
            self.canvas.create_text(10, 10, anchor="nw",
                                    text="Pillow not installed", fill="white")
            return
        try:
            cw = max(self.canvas.winfo_width(),  100)
            ch = max(self.canvas.winfo_height(), 100)
            iw, ih = self._viewer_image.size
            scale = min(cw / iw, ch / ih, 1.0)
            tw = max(1, int(iw * scale))
            th = max(1, int(ih * scale))
            thumb = self._viewer_image.resize((tw, th), Image.Resampling.LANCZOS)
            self._viewer_tk = ImageTk.PhotoImage(thumb)
            self.canvas.delete("all")
            ix = cw // 2 - tw // 2
            iy = ch // 2 - th // 2
            self._photo_display_rect = (ix, iy, ix + tw, iy + th)
            self.canvas.create_image(cw // 2, ch // 2,
                                     anchor="center", image=self._viewer_tk)
        except Exception as e:
            self.canvas.delete("all")
            self.canvas.create_text(10, 10, anchor="nw",
                                    text=f"Cannot display image:\n{e}",
                                    fill="red", font=("TkDefaultFont", 10))

    def _on_canvas_resize(self, _event=None):
        if self._viewer_image is not None:
            self._display_photo()

    def _open_caption_editor(self, _event=None):
        """Ctrl+Click on canvas — popup with larger image + editable caption."""
        if self._viewer_image is None or not PIL_AVAILABLE:
            return
        if self._caption_editor_open:
            return
        self._caption_editor_open = True

        parent = self.root
        win = tk.Toplevel(parent)
        name = (self._current_image_dict or {}).get("name") or \
               (self._current_image_dict or {}).get("file", "")
        win.title("Caption Editor")
        win.resizable(True, True)
        win.transient(parent)
        win.lift()

        # Selectable filename heading
        heading_var = tk.StringVar(value=name)
        tk.Entry(win, textvariable=heading_var, state="readonly",
                 readonlybackground=win.cget("bg"),
                 relief="flat", font=("TkDefaultFont", 10, "bold"),
                 justify="center").pack(fill="x", padx=8, pady=(8, 2))

        # Photo canvas
        photo_canvas = tk.Canvas(win, bg="#1a1a1a", cursor="hand2")
        photo_canvas.pack(fill="both", expand=True, padx=8, pady=(2, 4))
        _popup_img_ref = [None]

        def _render_popup(event=None):
            if self._viewer_image is None:
                return
            cw = max(photo_canvas.winfo_width(),  100)
            ch = max(photo_canvas.winfo_height(), 100)
            iw, ih = self._viewer_image.size
            scale = min(cw / iw, ch / ih, 1.0)
            tw = max(1, int(iw * scale))
            th = max(1, int(ih * scale))
            thumb = self._viewer_image.resize((tw, th), Image.Resampling.LANCZOS)
            _popup_img_ref[0] = ImageTk.PhotoImage(thumb)
            photo_canvas.delete("all")
            photo_canvas.create_image(cw // 2, ch // 2, anchor="center",
                                      image=_popup_img_ref[0])

        photo_canvas.bind("<Configure>", _render_popup)

        # Caption field
        ttk.Label(win, text="Caption:").pack(anchor="w", padx=8)
        caption_txt = tk.Text(win, height=4, wrap="word")
        caption_txt.pack(fill="x", padx=8, pady=(0, 4))
        caption_txt.insert("1.0",
                           self.custom_vars["comments"].get("1.0", "end").strip())

        def _commit_and_close(_event=None):
            new_caption = caption_txt.get("1.0", "end").strip()
            w = self.custom_vars["comments"]
            w.delete("1.0", "end")
            if new_caption:
                w.insert("1.0", new_caption)
            w.edit_modified(True)
            self._caption_editor_open = False
            win.destroy()

        # Click on photo or close window to commit
        photo_canvas.bind("<Button-1>", _commit_and_close)
        win.protocol("WM_DELETE_WINDOW", _commit_and_close)
        # Safety net: if win is destroyed from outside (e.g. parent closes),
        # ensure the flag is always cleared so the editor can reopen.
        win.bind("<Destroy>",
                 lambda e: setattr(self, '_caption_editor_open', False)
                 if e.widget is win else None)

        # Size to 75% of the editor dialog, centred over it
        parent.update_idletasks()
        rw = parent.winfo_width()
        rh = parent.winfo_height()
        rx = parent.winfo_rootx()
        ry = parent.winfo_rooty()
        pw = max(500, int(rw * 0.75))
        ph = max(400, int(rh * 0.75))
        win.minsize(300, 250)
        win.geometry(f"{pw}x{ph}+{rx + (rw - pw) // 2}+{ry + (rh - ph) // 2}")

    # -----------------------------------------------------------------------
    # Custom fields (mirrors PhotosUploader)
    # -----------------------------------------------------------------------
    def _register_field_link(self, custom_key: str, exif_key: str | None,
                              iptc_tag: tuple, validate_fn=None):
        """Register a link between a custom StringVar, an EXIF key, and an IPTC tag.
        Changes to the custom field propagate into _exif_data (used by _load_iptc).
        """
        link = {
            'custom_key':  custom_key,
            'exif_key':    exif_key,
            'iptc_tag':    iptc_tag,
            'validate_fn': validate_fn,
            'syncing':     False,
        }
        self._field_links.append(link)

        def _on_custom_changed(*_):
            if link['syncing']:
                return
            value = self.custom_vars[custom_key].get().strip()
            if value and validate_fn is not None and not validate_fn(value):
                return
            link['syncing'] = True
            try:
                if exif_key is not None:
                    self._exif_data[exif_key] = value
            finally:
                link['syncing'] = False

        self.custom_vars[custom_key].trace_add('write', _on_custom_changed)

    def _load_iptc_from_image(self, pil_image: "Image.Image"):
        """Read IPTC from an already-loaded PIL Image and populate custom fields."""
        if not PIL_AVAILABLE:
            return
        iptc = {}
        try:
            iptc = IptcImagePlugin.getiptcinfo(pil_image) or {}
        except Exception as e:
            logger.debug(f"Could not read IPTC: {e}")

        # Pre-populate _exif_data with DateTimeOriginal (0x9003) — the camera standard
        # for "when taken".  PE has no separate _load_exif call, so we read it here.
        try:
            raw_exif = pil_image._getexif() if hasattr(pil_image, '_getexif') else None
            if raw_exif:
                dto = raw_exif.get(36867)  # 36867 = DateTimeOriginal (0x9003)
                if dto:
                    if isinstance(dto, bytes):
                        dto = dto.decode('utf-8', errors='replace')
                    self._exif_data['Date Created'] = str(dto).strip()
        except Exception:
            pass

        for link in self._field_links:
            raw = iptc.get(link['iptc_tag'], b'')
            if isinstance(raw, list):
                parts = [bytes(r).decode('utf-8', errors='replace').replace(',', '').strip()
                         for r in raw if r]
                value = ', '.join(p for p in parts if p)
            else:
                value = bytes(raw).decode('utf-8', errors='replace').strip() if raw else ''

            # For the photo date: prefer DateTimeOriginal (camera standard for "when taken");
            # use IPTC only as a fallback when EXIF is absent and the year is plausible.
            # For all other fields: keep original IPTC-first, EXIF-fallback behaviour.
            if link['custom_key'] == 'date_of_photo':
                exif_date = (self._exif_data.get(link['exif_key'], '')
                             if link['exif_key'] else '')
                if exif_date:
                    value = exif_date
                elif not _is_sensible_date(value):
                    value = ''
            elif not value and link['exif_key'] is not None:
                value = self._exif_data.get(link['exif_key'], '')

            if link['exif_key'] is not None:
                self._exif_data[link['exif_key']] = value

            persist_var = self.persist_vars.get(link['custom_key'])
            if persist_var and persist_var.get():
                continue

            link['syncing'] = True
            try:
                self.custom_vars[link['custom_key']].set(value)
            finally:
                link['syncing'] = False

    def _load_piwigo_metadata(self, img_dict: dict):
        """Populate custom fields from Piwigo API metadata, but only for fields
        that _load_iptc_from_image left empty.  IPTC embedded in the file wins."""

        def _set_if_empty(custom_key: str, value: str):
            if not value:
                return
            widget = self.custom_vars.get(custom_key)
            if widget is None:
                return
            persist_var = self.persist_vars.get(custom_key)
            if persist_var and persist_var.get():
                return
            if isinstance(widget, tk.Text):
                if not widget.get('1.0', 'end').strip():
                    widget.delete('1.0', 'end')
                    widget.insert('1.0', value)
            else:
                if not widget.get().strip():
                    widget.set(value)

        # Caption / comment
        _set_if_empty('comments', (img_dict.get("comment") or "").strip())

        # Photographer / source — Piwigo stores this as 'author'
        author = (img_dict.get("author") or
                  img_dict.get("author_name") or
                  img_dict.get("img_author") or "").strip()
        _set_if_empty('photo_source', author)

        # Date — Piwigo returns date_creation as 'YYYY-MM-DD HH:MM:SS' or 'YYYY-MM-DD'
        raw_date = (img_dict.get("date_creation") or "").strip()
        if raw_date:
            # Normalise to YYYY:MM:DD so _parse_date and _validate_date_field handle it
            normalised = raw_date.replace("-", ":", 2).split(" ")[0]  # YYYY:MM:DD
            _set_if_empty('date_of_photo', normalised)

        # Tags — Piwigo returns a list of tag dicts with 'name' keys
        raw_tags = img_dict.get("tags", [])
        if isinstance(raw_tags, list) and raw_tags:
            tag_str = ", ".join(
                t.get("name", "") for t in raw_tags if t.get("name"))
            _set_if_empty('tags', tag_str)

    def _load_custom_fields(self, image_id):
        """Populate custom fields from saved data (image_id key), falling back
        to whatever _load_iptc_from_image already wrote."""
        iptc_keys = {link['custom_key'] for link in self._field_links}
        data = self.custom_data.get(image_id)

        for key, widget in self.custom_vars.items():
            if self.persist_vars[key].get():
                continue
            if data is None:
                # No saved data: clear fields that have no IPTC source
                if key not in iptc_keys:
                    if isinstance(widget, tk.Text):
                        widget.delete('1.0', "end")
                    else:
                        widget.set('')
                continue
            val = data.get(key, '')
            if isinstance(widget, tk.Text):
                widget.delete('1.0', "end")
                widget.insert('1.0', val)
            else:
                widget.set(val)

    def _save_current_custom_fields(self):
        if self._current_image_dict is None:
            return
        image_id = self._current_image_dict.get("id")
        data = {}
        for key, widget in self.custom_vars.items():
            if isinstance(widget, tk.Text):
                data[key] = widget.get('1.0', "end").strip()
            else:
                data[key] = widget.get()
        self.custom_data[image_id] = data

    def _unsaved_field_labels(self) -> list:
        """Which custom fields have been typed into since the photo loaded."""
        return _changed_field_labels(self._loaded_fields,
                                     self._editor_field_values(),
                                     dict(CUSTOM_FIELDS))

    def _confirm_discard_edits(self, parent=None, action: str = "Continue") -> bool:
        """Ask before throwing away work that has not reached Piwigo -- edits to
        the photo, text typed into the fields, or both.  True to go ahead.

        Answering yes clears both marks: the user has been told and chosen, so
        the next thing they do must not ask again about the same work.
        """
        photo_edited = self._photo_edited
        fields       = self._unsaved_field_labels()
        if not (photo_edited or fields):
            return True
        name = self._photo_label()

        parts = []
        if photo_edited:
            parts.append("the photo itself has been edited")
        if fields:
            parts.append("changes to " + ", ".join(fields))

        if not messagebox.askyesno(
                "Not Uploaded Yet",
                f'For "{name}", {" and ".join(parts)}.\n\n'
                "None of it has been uploaded to Piwigo.\n\n"
                f"{action} without uploading?",
                icon="warning", parent=parent or self.root):
            return False
        self._work_settled()
        return True

    def _photo_label(self) -> str:
        """What to call the photo on screen.

        The stored file name normally, the title when that is a tempfile's:
        a photo whose pixels an older PhotosEditor uploaded is stored as
        "tmp2qfmcfwp.JPG", and only its title still says what it really is.
        """
        img = self._current_image_dict or {}
        stored = img.get("file") or ""
        if stored and not _looks_like_temp_upload_name(stored):
            return stored
        return img.get("name") or stored or "this photo"

    def _work_settled(self):
        """This photo's edits are dealt with, whether by uploading them or by
        deciding against it.  Nothing further should ask about them."""
        self._photo_edited  = False
        self._loaded_fields = self._editor_field_values()

    # -----------------------------------------------------------------------
    # Settings
    # -----------------------------------------------------------------------
    @staticmethod
    def _settings_rows() -> "tuple[list, list]":
        """What the Settings window shows: the settings PhotosEditor reads, and
        anything else the file happens to hold.

        Each known row is (label, shown value, from_file, description).  A
        setting the file does not mention shows the value the program will
        actually use, marked as a default, so what is missing is as plain as
        what is there.
        """
        params = _store.load_op_params()
        known = []
        for setting in _OP_PARAMS:
            in_file = setting.key in params
            value = params[setting.key] if in_file else setting.default
            shown = _setting_display(setting, value) or "(not set)"
            if setting.unit and value is not None:
                shown += f" {setting.unit}"
            known.append((setting.label, shown, in_file, setting.description))
        return known, PhotosEditor._unused_settings(params)

    @staticmethod
    def _unused_settings(params: dict) -> list:
        """Keys the file carries that this program never reads -- leftovers from
        an older version, or another program's.  Shown, and dropped on save."""
        return sorted((k, _format_setting(v)) for k, v in params.items()
                      if k not in {s.key for s in _OP_PARAMS})

    @staticmethod
    def _settings_to_write(values: dict) -> dict:
        """The file as it should look, given the values from the window.

        Only the settings this program reads, and only those that have a value:
        a blank one is left out rather than written as null, and anything the
        program does not read goes with it.
        """
        out = {}
        for setting in _OP_PARAMS:
            value = values.get(setting.key, setting.default)
            if value is not None:
                out[setting.key] = value
        return out

    def _unsaved_work(self) -> list:
        """What would be lost by restarting now, in words.  Empty if nothing."""
        blockers = []
        if self._in_flight:
            blockers += [f"{op.description} is still running" for op in self._in_flight]
        self._save_current_custom_fields()
        if self._photo_edited:
            blockers.append("the photo on screen has been edited and not uploaded")
        fields = self._unsaved_field_labels()
        if fields:
            blockers.append("changes to " + ", ".join(fields) + " have not been uploaded")
        return blockers

    @staticmethod
    def _browse_start(var: tk.StringVar) -> str:
        """Where a chooser should open: the folder the box already names, or
        the one holding the first file it names.  Choosing a neighbour of what
        is already set is then a short trip."""
        first = (var.get() or "").split(";")[0].strip()
        if not first:
            return ""
        path = Path(first)
        return str(path if path.is_dir() else path.parent)

    def _browse_folder_of_logs(self, parent, var: tk.StringVar,
                               setting: "_Setting"):
        """Folder…: every log in one folder, the ones there now and any
        SlideShow writes later.

        Chosen by picking one of the files that make it the right folder: the
        folder chooser shows only folders, so it cannot be used to tell the
        right one from an empty one, which is the whole question here.
        """
        folder = _pick_folder_by_its_files(
            parent, f"Select any {setting.browse_glob} file in the folder",
            setting.browse_glob, self._browse_start(var))
        if not folder:
            return
        if _count_matching(folder, setting.browse_glob) < 1:
            messagebox.showwarning(
                "No SlideShow Files",
                f"There are no {setting.browse_glob} files in\n{folder}\n\n"
                "Nothing has been changed.", parent=parent)
            return
        var.set(folder)

    def _browse_particular_logs(self, parent, var: tk.StringVar,
                                setting: "_Setting"):
        """Files…: these logs and no others.

        Files that are not SlideShow logs have nothing in them to review, so
        they are left out rather than stored and puzzled over later -- and if
        that leaves nothing at all, the setting is not touched.
        """
        start = self._browse_start(var)
        chosen = filedialog.askopenfilenames(
            parent=parent, multiple=True,
            title=f"Select the {setting.browse_glob} files to review",
            initialdir=start if start and Path(start).is_dir() else None,
            filetypes=[(f"SlideShow output files ({setting.browse_glob})",
                        setting.browse_glob), ("All files", "*.*")])
        if not chosen:
            return
        paths   = [Path(p) for p in chosen]
        logs    = [p for p in paths if p.match(setting.browse_glob)]
        ignored = [p.name for p in paths if p not in logs]
        if not logs:
            messagebox.showwarning(
                "No SlideShow Files",
                f"None of those are {setting.browse_glob} files, so there is "
                "nothing there to review.\n\nNothing has been changed.",
                parent=parent)
            return
        var.set("; ".join(str(p.resolve()) for p in logs))
        if ignored:
            messagebox.showinfo(
                "Not SlideShow Files",
                f"{len(logs)} file{'s' if len(logs) != 1 else ''} will be "
                f"reviewed.\n\nLeft out, not being {setting.browse_glob} "
                "files:\n\n  " + "\n  ".join(ignored), parent=parent)

    def _ss_reload_for_new_source(self):
        """Apply a changed SlideShow folder, or choice of logs, to a review
        that is already open.

        Every other setting is read from the file where it is used, so saving
        is all it takes.  This one is read once, as a review begins: the
        reports on screen came out of what is no longer the setting, so
        applying the change means putting the new logs' reports in their place
        -- a fresh review, which asks about unsaved edits the way leaving one
        always does.  Refusing that keeps the review that is running, and the
        new choice waits for the next one.
        """
        if self._mode != MODE_REVIEW:
            return                      # the next review reads the setting anyway
        # Leaving the Review tab asks about unsaved edits, but this is not a
        # tab switch: nothing has asked yet, so ask here.
        if not self._ss_confirm_discard():
            self.set_status("Settings saved — the new reports will come up the "
                            "next time you enter Review.")
            return
        self._exit_ss_review()
        self._enter_ss_review()

    def _offer_restart(self, settings: list):
        """A saved setting cannot take effect until the program restarts.

        The setting is already written, so nothing is riding on this: the
        change is in the file whatever happens next.  What is at stake is only
        whether it applies now or the next time PhotosEditor is started -- and
        it is never worth throwing away unsaved work for, so if there is any,
        the restart is not even offered.
        """
        named = ", ".join(settings)
        blockers = self._unsaved_work()
        if blockers:
            messagebox.showinfo(
                "Saved — Restart Later",
                f"{named} needs PhotosEditor to be restarted before it takes "
                f"effect.\n\nNot restarting now, because:\n\n  "
                + "\n  ".join(blockers)
                + "\n\nThe setting is saved and will apply the next time you "
                  "start PhotosEditor.", parent=self.root)
            return
        if not messagebox.askyesno(
                "Restart to Apply?",
                f"{named} needs PhotosEditor to be restarted before it takes "
                "effect.\n\nThe setting is saved either way.\n\nRestart now?",
                parent=self.root):
            self.set_status("Saved — it will apply the next time PhotosEditor starts.")
            return
        # _on_close does the usual saving of window state and albums, and can
        # still stop for a question, so only relaunch if it really closed.
        self._relaunch_on_exit = True
        self._on_close()
        if self._relaunch_on_exit and self.root.winfo_exists():
            self._relaunch_on_exit = False      # something said no; stay put

    def _show_settings(self):
        """Show and change the parameters file.

        Save writes it and the change is in force at once, every setting being
        read from the file at the moment it is used.  Should one ever need a
        restart, Save offers it -- and refuses to take one while there is work
        that a restart would throw away.
        """
        dlg = tk.Toplevel(self.root)
        dlg.title("PhotosEditor Settings")
        dlg.transient(self.root)
        dlg.grab_set()

        body = ttk.Frame(dlg, padding=(16, 14, 16, 8))
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="Settings, as the parameters file has them",
                  font=("TkDefaultFont", 10, "bold")).grid(
                      row=0, column=0, columnspan=3, sticky="w")
        ttk.Label(body, text=str(_store.params_file), foreground="gray",
                  font=("TkDefaultFont", 8)).grid(
                      row=1, column=0, columnspan=3, sticky="w", pady=(2, 10))

        rows = ttk.Frame(body)
        rows.grid(row=2, column=0, columnspan=3, sticky="nsew")
        rows.columnconfigure(2, weight=1)

        params  = _store.load_op_params()
        widgets = {}                    # key -> the variable holding its value
        r = 0
        for setting in _OP_PARAMS:
            in_file = setting.key in params
            value = params[setting.key] if in_file else setting.default
            ttk.Label(rows, text=f"{setting.label}:", anchor="e", width=26).grid(
                row=r, column=0, sticky="e", pady=(6, 0))
            if setting.kind == "bool":
                var = tk.BooleanVar(value=bool(value))
                ttk.Checkbutton(rows, variable=var).grid(
                    row=r, column=1, sticky="w", padx=(8, 6), pady=(6, 0))
            elif setting.kind == "folder":
                var = tk.StringVar(value=_setting_display(setting, value))
                box = ttk.Frame(rows)
                box.grid(row=r, column=1, columnspan=2, sticky="ew",
                         padx=(8, 6), pady=(6, 0))
                ttk.Entry(box, textvariable=var, width=44).pack(
                    side="left", fill="x", expand=True)
                # Two ways to choose, because they mean different things: a
                # folder is whatever is in it, the files are just those files
                ttk.Button(box, text="Folder…", width=8,
                           command=lambda v=var, s=setting:
                               self._browse_folder_of_logs(dlg, v, s)).pack(
                                   side="left", padx=(4, 0))
                ttk.Button(box, text="Files…", width=8,
                           command=lambda v=var, s=setting:
                               self._browse_particular_logs(dlg, v, s)).pack(
                                   side="left", padx=(4, 0))
                if setting.browse_glob:
                    # Say what the box amounts to, so the right choice can be
                    # told from a wrong one without leaving here
                    found = ttk.Label(rows, foreground="gray",
                                      font=("TkDefaultFont", 8))
                    found.grid(row=r + 1, column=1, columnspan=2, sticky="w",
                               padx=(8, 0))

                    def count(*_, v=var, s=setting, lbl=found):
                        text, colour = _ss_choice_summary(v.get(), s.browse_glob)
                        lbl.config(text=text, foreground=colour)
                    var.trace_add("write", count)
                    count()
                    r += 1              # the count takes a line of its own
            else:
                var = tk.StringVar(value=_setting_display(setting, value))
                box = ttk.Frame(rows)
                box.grid(row=r, column=1, sticky="w", padx=(8, 6), pady=(6, 0))
                ttk.Entry(box, textvariable=var, width=10).pack(side="left")
                if setting.unit:
                    ttk.Label(box, text=setting.unit).pack(side="left", padx=(4, 0))
            widgets[setting.key] = var
            if setting.kind != "folder":        # its box already spans that column
                ttk.Label(rows, text="" if in_file else "(default — not in the file)",
                          foreground="gray", font=("TkDefaultFont", 8)).grid(
                              row=r, column=2, sticky="w", pady=(6, 0))
            ttk.Label(rows, text=setting.description, foreground="#555555",
                      font=("TkDefaultFont", 8), wraplength=430,
                      justify="left").grid(row=r + 1, column=1, columnspan=2,
                                           sticky="w", padx=(8, 0))
            r += 2

        unused = self._unused_settings(params)
        if unused:
            ttk.Separator(rows, orient="horizontal").grid(
                row=r, column=0, columnspan=3, sticky="ew", pady=(12, 6))
            ttk.Label(rows, text="In the file but not used by PhotosEditor.  "
                                 "Saving will take these out:",
                      foreground="gray", font=("TkDefaultFont", 8),
                      wraplength=460, justify="left").grid(
                          row=r + 1, column=0, columnspan=3, sticky="w")
            r += 2
            for key, value in unused:
                ttk.Label(rows, text=f"{key}:", anchor="e", width=26,
                          foreground="gray").grid(row=r, column=0, sticky="e")
                ttk.Label(rows, text=value, foreground="gray").grid(
                    row=r, column=1, sticky="w", padx=(8, 0))
                r += 1

        ttk.Separator(body, orient="horizontal").grid(
            row=3, column=0, columnspan=3, sticky="ew", pady=(12, 6))
        ttk.Label(body, text="The Piwigo url, username and password are not "
                             "settings and are not shown here; they are kept "
                             f"in {_store.credentials_file.name}.",
                  foreground="gray", font=("TkDefaultFont", 8),
                  wraplength=520, justify="left").grid(
                      row=4, column=0, columnspan=3, sticky="w")

        def collect():
            """The typed values, or None having said what is wrong with them."""
            out, bad = {}, []
            for setting in _OP_PARAMS:
                if setting.kind == "bool":
                    out[setting.key] = bool(widgets[setting.key].get())
                    continue
                try:
                    out[setting.key] = _parse_setting(setting,
                                                      widgets[setting.key].get())
                except ValueError as e:
                    bad.append(str(e))
            if bad:
                messagebox.showerror("That cannot be saved", "\n".join(bad),
                                     parent=dlg)
                return None
            return out

        def save():
            values = collect()
            if values is None:
                return
            before = _store.load_op_params()
            after  = self._settings_to_write(values)
            if after == before:
                dlg.destroy()               # nothing to do, so do nothing
                return
            # What actually changed is a change of *effect*: a default written
            # down explicitly is not one, and neither is a key removed that the
            # program never read.  Both are worth doing and neither is news.
            changed = [s for s in _OP_PARAMS
                       if before.get(s.key, s.default) != after.get(s.key, s.default)]
            removed = [key for key, _ in self._unused_settings(before)]
            if not _save_op_params(after):
                messagebox.showerror(
                    "Could not save", "The settings file could not be written, "
                    "so nothing has been changed.", parent=dlg)
                return
            dlg.destroy()
            said = []
            if changed:
                said.append(", ".join(s.label.lower() for s in changed))
            if removed:
                said.append(f"{len(removed)} unused setting"
                            f"{'s' if len(removed) != 1 else ''} removed")
            self.set_status("Settings saved" + (": " + "; ".join(said) if said else "."))
            # Everything is read from the file where it is used, so a change is
            # already in force -- except in a review already under way, which
            # read the logs as it began and is showing the old ones' reports.
            if any(s.key == SS_REVIEW_DIR_KEY for s in changed):
                self._ss_reload_for_new_source()
            # Only a setting marked otherwise needs more.
            restart_for = [s.label for s in changed if s.restart_needed]
            if restart_for:
                self._offer_restart(restart_for)

        buttons = ttk.Frame(dlg, padding=(16, 4, 16, 14))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="Cancel", command=dlg.destroy).pack(side="right")
        save_btn = ttk.Button(buttons, text="Save", command=save)
        save_btn.pack(side="right", padx=(0, 8))
        dlg.bind("<Escape>", lambda e: dlg.destroy())      # Cancel
        dlg.protocol("WM_DELETE_WINDOW", dlg.destroy)      # so is the close box
        save_btn.focus_set()

        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        dlg.geometry(f"+{rx + (rw - dw)//2}+{max(ry + (rh - dh)//2, 0)}")

    def _confirm_upload_allowed(self, what: str, parent=None) -> bool:
        """Gate an operation that would change Piwigo.  True to let it through.

        Returns at once when uploading is turned on.  Otherwise it offers three
        ways out: leave the server alone (also what Escape and the close box
        do), let this one through without changing anything, or turn uploading
        on for good, which is written to the params file.
        """
        if _uploads_enabled():
            return True

        allowed = {'value': False}
        dlg = tk.Toplevel(parent or self.root)
        dlg.title("Uploading Is Turned Off")
        dlg.resizable(False, False)
        dlg.grab_set()
        dlg.protocol("WM_DELETE_WINDOW", lambda: dlg.destroy())     # = the first choice

        body = ttk.Frame(dlg, padding=(18, 14, 18, 6))
        body.pack(fill="both", expand=True)
        ttk.Label(body, text="Uploading to Piwigo is turned off.",
                  font=("TkDefaultFont", 10, "bold")).pack(anchor="w")
        ttk.Label(body, text=what, justify="left", wraplength=420,
                  padding=(0, 8, 0, 0)).pack(anchor="w")

        def choose(allow: bool, turn_on: bool = False):
            if turn_on and not _store.set_op_param(UPLOADS_ENABLED_KEY, True):
                messagebox.showwarning(
                    "Uploading Is Turned Off",
                    "Uploading could not be turned on: the settings file could "
                    "not be written.\n\nThis upload will go ahead, but the "
                    "setting has not been remembered.", parent=dlg)
            allowed['value'] = allow
            dlg.destroy()

        btns = ttk.Frame(dlg, padding=(18, 4, 18, 6))
        btns.pack(fill="x")
        stay = ttk.Button(btns, text="Continue without uploading",
                          command=lambda: choose(False))
        stay.pack(side="left")
        ttk.Button(btns, text="Allow this upload only",
                   command=lambda: choose(True)).pack(side="left", padx=8)
        ttk.Button(btns, text="Turn uploading on",
                   command=lambda: choose(True, turn_on=True)).pack(side="left")
        ttk.Label(dlg, padding=(18, 0, 18, 12), foreground="gray",
                  font=("TkDefaultFont", 8),
                  text="Turning it on is remembered in PhotosEditor Params.json "
                       "and applies to every later upload.").pack(anchor="w")

        dlg.bind("<Escape>", lambda e: choose(False))
        stay.focus_set()
        self.root.update_idletasks()
        dlg.update_idletasks()
        rw, rh = self.root.winfo_width(), self.root.winfo_height()
        rx, ry = self.root.winfo_rootx(), self.root.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        dlg.geometry(f"+{rx + (rw - dw) // 2}+{ry + (rh - dh) // 2}")
        dlg.wait_window()
        return allowed['value']

    def _editor_field_values(self) -> dict:
        """The custom fields as they stand, for comparing against what loaded."""
        return {key: (widget.get('1.0', 'end').strip()
                      if isinstance(widget, tk.Text) else widget.get().strip())
                for key, widget in self.custom_vars.items()}

    def _clear_editor(self):
        self._viewer_image       = None
        self._viewer_tk          = None
        self._current_image_dict = None
        self._editor_load_id     = None  # a fetch still on its way is not wanted now
        self._loaded_fields      = {}
        self._loaded_full_size   = True
        self._exif_data          = {}
        self._orig_exif          = b""   # not this photo's, once it has gone
        self._orig_bytes         = b""
        self.photo_label_var.set("No photo selected")
        self.photo_dim_var.set("")
        self.url_var.set("")
        self.canvas.delete("all")
        self.upload_photo_btn.config(state="disabled")
        self.rotate_right_btn.config(state="disabled")
        self.rotate_left_btn.config(state="disabled")
        self.rotate_180_btn.config(state="disabled")
        self.undo_btn.config(state="disabled")
        self.revert_btn.config(state="disabled")
        self._edit_history.clear()
        self._clear_crop_rect()
        for widget in self.custom_vars.values():
            if isinstance(widget, tk.Text):
                widget.delete('1.0', "end")
            else:
                widget.set('')
        self._validate_caption_field()
        self._validate_date_field()

    def _toggle_needs_id_tag(self):
        """Toggle 'Needs-ID' in the tags field."""
        var = self.custom_vars.get('tags')
        if var is None:
            return
        current = {t.strip() for t in var.get().split(',') if t.strip()}
        if 'Needs-ID' in current:
            current.discard('Needs-ID')
        else:
            current.add('Needs-ID')
        var.set(', '.join(sorted(current)))

    _SHORTCUTS = [
        ("Ctrl+U / Ctrl+S", "Upload current photo"),
        ("Ctrl+Y",          "Crop photo"),
        ("Ctrl+Z",          "Undo last edit"),
        ("Ctrl+I",          "Open in IrfanView"),
        ("Ctrl+L",          'Prepend "L-R: " to caption'),
        ("Shift+Ctrl+L",    'Replace caption with "L-R: "'),
        ("Ctrl+N",          'Toggle "Needs-ID" tag'),
        ("Escape",          "Close editor"),
        ("Ctrl+H",          "Show this help"),
    ]

    def _show_shortcuts_help(self):
        parent = self.root
        dlg = tk.Toplevel(parent)
        dlg.title("Keyboard Shortcuts")
        dlg.resizable(False, False)
        dlg.grab_set()
        frame = ttk.Frame(dlg, padding=16)
        frame.pack(fill='both', expand=True)
        for row, (keys, desc) in enumerate(self._SHORTCUTS):
            ttk.Label(frame, text=keys, font=("TkFixedFont", 10, "bold"),
                      anchor='e').grid(row=row, column=0, sticky='e', padx=(0, 12), pady=2)
            ttk.Label(frame, text=desc, anchor='w').grid(
                row=row, column=1, sticky='w', pady=2)
        ttk.Button(frame, text="Close", command=dlg.destroy).grid(
            row=len(self._SHORTCUTS), column=0, columnspan=2, pady=(12, 0))
        dlg.bind('<Escape>', lambda e: dlg.destroy())
        dlg.bind('<Return>', lambda e: dlg.destroy())
        # Centre over parent
        parent.update_idletasks()
        dlg.update_idletasks()
        pw, ph = parent.winfo_width(), parent.winfo_height()
        px, py = parent.winfo_rootx(), parent.winfo_rooty()
        dw, dh = dlg.winfo_reqwidth(), dlg.winfo_reqheight()
        dlg.geometry(f"+{px + (pw - dw) // 2}+{py + (ph - dh) // 2}")

    def _insert_lr_prefix(self, replace: bool = False):
        """Insert 'L-R: ' into the caption field, optionally clearing it first."""
        widget = self.custom_vars.get('comments')
        if widget is None:
            return
        if replace:
            widget.delete('1.0', 'end')
        widget.insert('1.0', 'L-R: ')
        widget.mark_set('insert', '1.5')
        widget.focus_set()

    def _open_tag_picker(self):
        """Open the shared tag picker dialog."""
        TagHandler.show_tag_picker(self.root, self.custom_vars['tags'], self._tag_cache)

    # -----------------------------------------------------------------------
    # Field validation (identical to PhotosUploader)
    # -----------------------------------------------------------------------
    def _validate_caption_field(self):
        widget = self.custom_vars['comments']
        # Caption is optional — only mark invalid if it contains whitespace-only text
        # (a non-empty but blank caption is a user mistake; truly empty is fine).
        value  = widget.get('1.0', "end")
        raw    = value.rstrip('\n')          # tk.Text always appends a trailing newline
        valid  = raw == '' or bool(raw.strip())
        self._field_validity['caption'] = valid
        widget.config(bg='pink' if not valid else 'white')

    def _validate_date_field(self):
        text   = self.custom_vars['date_of_photo'].get()
        parsed = self._parse_date(text)
        valid  = (parsed is not None and
                  self._DATE_MIN_YEAR <= parsed.year <= self._DATE_MAX_YEAR)
        self._field_validity['date'] = valid
        self.date_entry.config(bg='pink' if not valid else 'white')

    # -----------------------------------------------------------------------
    # Date parsing (identical to PhotosUploader)
    # -----------------------------------------------------------------------
    @staticmethod
    @staticmethod
    def _expand_year(yy: int) -> int:
        return DateUtils.expand_year(yy)

    def _parse_date(self, text: str) -> "datetime | None":
        return DateUtils.parse_date(text)


# ---------------------------------------------------------------------------
# Entry point
# ---------------------------------------------------------------------------
# For users upgrading from an older release: if this file is on disk only under an older name --
# one differing just in case (e.g. "...State.json"), or an explicit old name passed in (e.g.
# "...positions.json") -- rename it to the current name so their saved data carries over.  A
# no-op once a file with the current name exists.
def _UseCanonicalFilename(path: str, *oldNames: str) -> None:
    folder, want=os.path.split(str(path))
    folder=folder or "."
    try:
        here=os.listdir(folder)
    except OSError:
        return
    if want in here:
        return
    for old in [*oldNames, *(n for n in here if n.lower() == want.lower())]:
        old=os.path.basename(str(old))
        src=os.path.join(folder, old)
        if old != want and os.path.exists(src):
            try:
                os.rename(src, src+".tmp~")
                os.rename(src+".tmp~", os.path.join(folder, want))
            except OSError:
                pass
            return


def main():
    _UseCanonicalFilename(str(STATE_FILE))
    root = tk.Tk()
    app = PhotosEditor(root)
    root.mainloop()
    # A setting that could not take effect in the running program asked for a
    # restart.  Doing it out here, after the window has gone and its state has
    # been saved, rather than from inside a callback with Tk half torn down.
    if getattr(app, "_relaunch_on_exit", False):
        subprocess.Popen(_relaunch_command(), cwd=str(_SCRIPT_DIR))


if __name__ == "__main__":
    try:
        main()
    except Exception as _exc:
        import traceback
        _crash_log = _SCRIPT_DIR / "PhotosEditor Crash.log"
        try:
            with open(_crash_log, "w", encoding="utf-8") as _f:
                traceback.print_exc(file=_f)
        except OSError:
            pass
        try:
            import tkinter as _tk
            import tkinter.messagebox as _mb
            _tk.Tk().withdraw()
            _mb.showerror(
                "Unexpected Error",
                f"PhotosEditor crashed:\n\n{_exc}\n\n"
                f"Details written to:\n{_crash_log}")
        except Exception:
            pass
        sys.exit(1)
