"""Read-only checks for evidence availability, public manifests and remote refs."""
from pathlib import PurePosixPath
import re


def inspect_share(path):
    try:
        path.stat()
    except OSError as exc:
        return {"status": "UNKNOWN", "reason": type(exc).__name__,
                "error_code": getattr(exc, "winerror", None) or exc.errno}
    return {"status": "PASS", "scope": "path metadata only"}


def review_manifest(entries, approved):
    """Entries are relative paths paired with the proposed file contents in bytes."""
    for name, data in entries.items():
        path = PurePosixPath(name)
        if (name not in approved or path.is_absolute() or path.as_posix() != name
                or not path.parts or ".." in path.parts or ":" in name or "\\" in name
                or set(part.casefold() for part in path.parts) & {"private", "field", "blind"}
                or path.suffix.lower() in {".h5", ".hdf5", ".ini"}
                or re.search(rb"\\\\[\w.-]+\\|(?<!:)//[\w.-]+/", data)):
            return {"status": "FAIL", "blocked": name}
    return {"status": "PASS", "count": len(entries)}


def compare_ref(reviewed, remote):
    if not re.fullmatch("[0-9a-f]{40}", reviewed):
        raise ValueError("expected a full commit SHA")
    return {"status": "PASS" if reviewed == remote else "FAIL",
            "reviewed": reviewed, "remote": remote}
