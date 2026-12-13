"""Check benchmark families, identical files and text copied across platforms."""
from hashlib import sha256
import json
from pathlib import PurePosixPath
import re


CASE_ID = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,79}$")
MUTATIONS = {"source-stale", "claim-inject"}


def load_json(path):
    def unique(items):
        result = {}
        for key, value in items:
            if key in result:
                raise ValueError(f"duplicate JSON key {key}")
            result[key] = value
        return result

    def nonfinite(value):
        raise ValueError(f"non-finite JSON value {value}")

    return json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=unique,
                      parse_constant=nonfinite)


def digest(path):
    h = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(128 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def _text_digest(path):
    # Keep byte hashes in receipts. Compare text across Git LF / CRLF checkouts
    # separately so a line-ending conversion cannot hide a shared input.
    h = sha256()
    with path.open("rb") as stream:
        for line in stream:
            h.update(line.replace(b"\r\n", b"\n"))
    return h.hexdigest()


def contained(root, value):
    if not isinstance(value, str) or not value or "\\" in value or ":" in value:
        raise ValueError("expected a portable benchmark-relative path")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or path.as_posix() != value or not path.parts:
        raise ValueError("benchmark path may not escape the corpus")
    result = root
    for part in path.parts:
        result /= part
        if result.is_symlink() or getattr(result, "is_junction", lambda: False)():
            raise ValueError("benchmark paths may not follow links")
    return result


def fingerprints(path):
    if path.is_file():
        return {".": digest(path)}
    if not path.is_dir():
        raise ValueError("benchmark case input does not exist")
    files = {}
    for child in sorted(path.rglob("*")):
        relative = child.relative_to(path).as_posix()
        contained(path, relative)
        if child.is_file():
            files[relative] = digest(child)
    if not files:
        raise ValueError("case has no source files")
    return files


def read_manifest(manifest):
    data = load_json(manifest)
    if not isinstance(data, dict) or type(data.get("schema_version")) is not int or data["schema_version"] != 1:
        raise ValueError("expected a v1 benchmark manifest")
    cases = data.get("cases")
    if not isinstance(cases, list) or not cases:
        raise ValueError("expected a nonempty case list")
    ids = set()
    for case in cases:
        if not isinstance(case, dict) or not isinstance(case.get("id"),str) or not CASE_ID.fullmatch(case["id"]):
            raise ValueError("invalid case identifier")
        if case["id"].casefold() in ids:
            raise ValueError("duplicate case identifier")
        ids.add(case["id"].casefold())
        if case.get("split") not in {"dev","blind"} or case.get("source_kind") not in {"paper","code","mixed","project"}:
            raise ValueError("invalid case split or source_kind")
        if not isinstance(case.get("family"),str) or not case["family"].strip():
            raise ValueError("missing primary family")
        origins = case.get("origins")
        if not isinstance(origins,list) or not origins or not all(isinstance(x,str) and x.strip() for x in origins):
            raise ValueError("expected declared paper/source/template origins")
        if case.get("command") not in {"formalize-check","check"}:
            raise ValueError("unsupported case command")
        if "mutation" in case and (case["mutation"] not in MUTATIONS or case["command"]!="formalize-check"):
            raise ValueError("unsupported case mutation")
        contained(manifest.parent, case.get("input"))
    return data


def split_index(manifests):
    groups = {}
    for manifest, data in manifests:
        for case in data["cases"]:
            index = groups.setdefault(case["split"],{k:set() for k in ("family","origin","case","content","text")})
            index["case"].add(case["id"].casefold())
            family = case["family"].strip().casefold()
            index["family"].add(family)
            index["origin"].update(x.strip().casefold() for x in case["origins"])
            source = contained(manifest.parent, case["input"])
            for relative, checksum in fingerprints(source).items():
                index["content"].add(checksum)
                path = source if relative == "." else source / relative
                if path.suffix.lower() in {".py", ".txt", ".md", ".tex", ".json"}:
                    index["text"].add(_text_digest(path))
    return groups


def verify_isolation(manifests):
    groups = split_index(manifests)
    if set(groups)!={"dev","blind"}:
        return {"status":"NOT_RUN","reason":"Only one split supplied"}
    a,b = groups["dev"],groups["blind"]
    overlap = {key:len(a[key]&b[key]) for key in a if a[key]&b[key]}
    family_origins = (a["family"]|a["origin"]) & (b["family"]|b["origin"])
    if family_origins:
        overlap["family_or_origin"] = len(family_origins)
    if overlap:
        raise ValueError(f"benchmark split leakage by group count {overlap}")
    return {"status":"PASS","checked":["case","family","origin","content","text"]}
