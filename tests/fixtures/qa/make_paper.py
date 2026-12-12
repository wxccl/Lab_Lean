"""Build a deterministic, selectable-text PDF for a synthetic test paper."""

from pathlib import Path
import sys


def text_pdf(lines: list[str]) -> bytes:
    commands = [b"BT", b"/F1 11 Tf", b"44 750 Td", b"16 TL"]
    for line in lines:
        literal = line.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
        commands.extend([f"({literal}) Tj".encode("ascii"), b"T*"])
    stream = b"\n".join([*commands, b"ET", b""])
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Count 1 /Kids [3 0 R] >>",
        (b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
         b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>"),
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
        f"<< /Length {len(stream)} >>\nstream\n".encode("ascii") + stream + b"endstream",
    ]
    pdf = bytearray(b"%PDF-1.4\n")
    starts = []
    for number, obj in enumerate(objects, 1):
        starts.append(len(pdf))
        pdf.extend(f"{number} 0 obj\n".encode("ascii") + obj + b"\nendobj\n")
    xref = len(pdf)
    pdf.extend(f"xref\n0 {len(starts) + 1}\n0000000000 65535 f \n".encode("ascii"))
    for start in starts:
        pdf.extend(f"{start:010d} 00000 n \n".encode("ascii"))
    pdf.extend(
        f"trailer\n<< /Size {len(starts) + 1} /Root 1 0 R >>\nstartxref\n{xref}\n%%EOF\n"
        .encode("ascii")
    )
    return bytes(pdf)


if __name__ == "__main__":
    text, destination = map(Path, sys.argv[1:])
    destination.write_bytes(text_pdf(text.read_text(encoding="ascii").splitlines()))
