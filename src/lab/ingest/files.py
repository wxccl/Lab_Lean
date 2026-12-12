"""Bounded intake of local source snapshots."""

from __future__ import annotations

from pathlib import Path
from dataclasses import dataclass
import hashlib
import stat

MAX_DOCUMENT_BYTES = 8 * 1024 * 1024
MAX_TEXT_BYTES = 512 * 1024
MAX_SOURCES = 32
MAX_TOTAL_BYTES = 16 * 1024 * 1024
MAX_DIRECTORY_ENTRIES = 256
MAX_DEPTH = 3

PAPER_SUFFIXES = {".pdf", ".md", ".txt", ".tex"}
SUPPORTED_SUFFIXES = PAPER_SUFFIXES | {".py"}

class IntakeError(ValueError):
    """The input cannot be read safely or does not match the intake contract."""

@dataclass(frozen=True)
class Source:
    name: str
    data: bytes
    role: str

    @property
    def sha256(self) -> str:
        return hashlib.sha256(self.data).hexdigest()

    def as_text(self) -> str:
        try:
            if self.role == "sequence":
                from tokenize import detect_encoding
                from io import BytesIO
                encoding, _ = detect_encoding(BytesIO(self.data).readline)
                return self.data.decode(encoding)
            return self.data.decode("utf-8-sig")
        except (UnicodeError, LookupError, SyntaxError) as exc:
            raise IntakeError(f"{self.name} has an unsupported or damaged text encoding") from exc

def reject_redirection(path: Path) -> None:
    """Reject symlinks, including reparse points on Windows."""
    info = path.lstat()
    win_reparse = getattr(stat, "FILE_ATTRIBUTE_REPARSE_POINT", 0)
    if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & win_reparse:
        raise IntakeError(f"redirected input is unsupported: {path.name}")

def read_source(path: Path, root: Path) -> Source:
    reject_redirection(path)
    suffix = path.suffix.lower()
    if suffix not in SUPPORTED_SUFFIXES:
        raise IntakeError(f"unsupported input type: {path.name}")
    if not path.is_file():
        raise IntakeError(f"expected an ordinary file: {path.name}")
    limit = MAX_DOCUMENT_BYTES if suffix == ".pdf" else MAX_TEXT_BYTES
    with path.open("rb") as stream:
        data = stream.read(limit + 1)
    if len(data) > limit:
        raise IntakeError(f"input exceeds {limit} bytes: {path.name}")
    role = "paper" if suffix in PAPER_SUFFIXES else "sequence"
    return Source(path.relative_to(root).as_posix(), data, role)

def collect(path: Path) -> list[Source]:
    """Use regular files within an explicit local directory; never follow links."""
    reject_redirection(path)
    if path.is_file():
        return [read_source(path, path.parent)]
    if not path.is_dir():
        raise IntakeError("input must be a file or directory")
    result: list[Source] = []
    entries = 0
    total_bytes = 0

    def visit(folder: Path, depth: int) -> None:
        nonlocal entries, total_bytes
        for member in folder.iterdir():
            entries += 1
            if entries > MAX_DIRECTORY_ENTRIES:
                raise IntakeError("too many directory entries; give a smaller input folder")
            if member.name.startswith(".") or member.name in {"__pycache__", "report"}:
                continue
            reject_redirection(member)
            if member.is_dir():
                if member.suffix.casefold() != ".lab":
                    if depth >= MAX_DEPTH:
                        raise IntakeError("input nesting is too deep; give a smaller input folder")
                    visit(member, depth + 1)
            elif member.suffix.lower() in SUPPORTED_SUFFIXES:
                if len(result) >= MAX_SOURCES:
                    raise IntakeError("too many source files; give a smaller input folder")
                source = read_source(member, path)
                total_bytes += len(source.data)
                if total_bytes > MAX_TOTAL_BYTES:
                    raise IntakeError("total input exceeds source size budget")
                result.append(source)

    visit(path, 0)
    if not result:
        raise IntakeError("no supported source files found")
    return sorted(result, key=lambda item: item.name)
