"""Generate a public one-page fixture from authored text."""
from pathlib import Path


def build_pdf(lines):
    def escape(line):
        return line.replace("\\", "\\\\").replace("(", "\\(").replace(")", "\\)")
    commands = ["BT /F1 12 Tf 50 730 Td 15 TL"]
    for line in lines:
        commands.append(f"({escape(line)}) Tj T*")
    stream = ("\n".join(commands + ["ET"]) + "\n").encode("ascii")
    objects = [
        b"<< /Type /Catalog /Pages 2 0 R >>",
        b"<< /Type /Pages /Count 1 /Kids [3 0 R] >>",
        b"<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] "
        b"/Resources << /Font << /F1 4 0 R >> >> /Contents 5 0 R >>",
        b"<< /Type /Font /Subtype /Type1 /BaseFont /Helvetica >>",
        f"<< /Length {len(stream)} >>\nstream\n".encode("ascii") + stream + b"endstream",
    ]
    document = bytearray(b"%PDF-1.4\n")
    offsets = [0]
    for index, obj in enumerate(objects, 1):
        offsets.append(len(document))
        document.extend(f"{index} 0 obj\n".encode("ascii") + obj + b"\nendobj\n")
    start = len(document)
    document.extend(f"xref\n0 {len(offsets)}\n".encode("ascii"))
    for index, offset in enumerate(offsets):
        state = "00000 n" if index else "65535 f"
        document.extend(f"{offset:010d} {state}\r\n".encode("ascii"))
    document.extend(f"trailer\n<< /Size {len(offsets)} /Root 1 0 R >>\nstartxref\n{start}\n%%EOF\n".encode("ascii"))
    return bytes(document)


if __name__ == "__main__":
    base = Path(__file__).parent / "inputs" / "paper-pdf"
    lines = (base / "methods.txt").read_text(encoding="utf-8").splitlines()
    (base / "article.pdf").write_bytes(build_pdf(lines))
