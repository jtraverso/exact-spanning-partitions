"""Verify manuscript sources, rendered artifacts, and the pinned proof archive."""

from hashlib import sha256
from collections import Counter
import os
from pathlib import Path
import re
import sys

from verify_proof_archive import check_archive, parse_manifest


edition = Path(__file__).resolve().parents[1]
official = "https://github.com/jtraverso/exact-spanning-partitions"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_document(source, *, manuscript):
    raw = source.read_text(encoding="utf-8")
    tex = source.with_suffix(".tex").read_text(encoding="utf-8")
    pdf = source.with_suffix(".pdf").read_bytes()
    require("1.0" in raw and official in raw, f"{source.name}: publication metadata")
    require("1.0" in tex and official in tex, f"{source.name}: TeX publication metadata")
    require(pdf.startswith(b"%PDF-") and b"%%EOF" in pdf[-128:],
            f"{source.name}: invalid PDF")
    require(raw.count("\n$$\n") % 2 == 0, f"{source.name}: unbalanced display math")
    if manuscript:
        refs = re.split(r"(?m)^## (?:References|Referencias)\s*$", raw)
        require(len(refs) == 2, f"{source.name}: reference heading")
        numbers = re.findall(r"(?m)^\[(\d+)\] ", refs[1])
        require(numbers == [str(i) for i in range(1, 33)],
                f"{source.name}: reference numbering")
        require("10.1007/BF01433466" in refs[1], f"{source.name}: Mader reference")
        for link in re.findall(r"!\[[^\]]*\]\(([^)]+)\)", raw):
            require((source.parent / link).is_file(), f"{source.name}: missing {link}")
    print(f"{source.name}: source, TeX and PDF checked")
    return raw


def check_bilingual(english, spanish):
    for pattern in (r"(?ms)^\$\$\n(.*?)\n\$\$$", r"(?ms)^```lean\n(.*?)\n```$"):
        require(re.findall(pattern, english) == re.findall(pattern, spanish),
                "Bilingual display or Lean source differs")
    inline = r"(?<!\$)\$([^$\n]+)\$(?!\$)"
    require(Counter(re.findall(inline, english)) == Counter(re.findall(inline, spanish)),
            "Bilingual inline-math inventory differs")
    print("Bilingual mathematical content: identical displays, Lean source and inline formulas")


def check_manifest():
    path = edition / "04_integrity/SHA256SUMS"
    manifest = parse_manifest(path.read_text(encoding="utf-8"))
    files = {p.relative_to(edition).as_posix() for p in edition.rglob("*")
             if p.is_file() and p != path and "__pycache__" not in p.parts}
    require(set(manifest) == files, "Edition manifest coverage")
    for name, digest in manifest.items():
        value = sha256((edition / name).read_bytes()).hexdigest()
        require(value == digest, f"Edition hash mismatch: {name}")
    print(f"Edition manifest: {len(manifest)} files")


def main():
    os.environ["PYTHONUTF8"] = "1"
    check_manifest()
    check_archive(edition, only_sources=False)
    manuscripts = []
    for language in ("en", "es"):
        path = edition / f"01_manuscript/dense-vt-spanning-partitions-{language}.md"
        manuscripts.append(check_document(path, manuscript=True))
        check_document(edition / f"05_formalization/companion-{language}.md", manuscript=False)
    check_bilingual(*manuscripts)
    print("PASS: edition integrity and archived proof evidence")


if __name__ == "__main__":
    main()
