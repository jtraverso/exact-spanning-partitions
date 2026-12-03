"""Verify the distributed manuscript and proof archive with Python 3.11+."""
from hashlib import sha1, sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


def require(condition, message):
    if not condition:
        raise ValueError(message)


def parse_manifest(raw):
    result = {}
    for line in raw.splitlines():
        digest, path = line.split("  ", 1)
        require(re.fullmatch("[0-9a-f]{64}", digest), f"Malformed digest for {path}")
        require(path not in result, f"Duplicate manifest entry: {path}")
        result[path] = digest
    return result


def digest(data):
    return sha256(data).hexdigest()


def check_supplement(project, release, folder, source, workflow, transcript, targets):
    example = project / "evidence" / folder
    outside = release / "02_validation" / folder
    inner_files = {p.name for p in example.iterdir() if p.is_file()}
    outer_files = {p.name for p in outside.iterdir() if p.is_file()}
    require(inner_files == outer_files, f"{folder} distribution and archive differ")
    for name in sorted(inner_files):
        require((example / name).read_bytes() == (outside / name).read_bytes(),
                f"{folder} distribution and archive differ at {name}")
    run = json.loads((example / "run.json").read_text())
    require(re.fullmatch("[0-9a-f]{40}", run["head_sha"]) and run["conclusion"] == "success",
            f"{folder} needs a successful run at a pinned commit")
    require({source, workflow, transcript} <= set(run["sha256"]),
            f"{folder} is missing a source, workflow or transcript SHA-256")
    require({source, workflow} == set(run["git_blob_ids"]),
            f"{folder} is missing a source or workflow Git blob ID")
    for name, expected in run["sha256"].items():
        require(digest((example / name).read_bytes()) == expected, f"{folder} SHA-256 for {name}")
    for name, oid in run["git_blob_ids"].items():
        raw = (example / name).read_bytes()
        require(sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() == oid,
                f"{folder} Git blob for {name}")
    audit = example / source
    names = re.findall(r"^#print axioms (\S+)$", audit.read_text(), flags=re.M)
    require(len(names) == len(targets) and set(names) == targets, f"{folder} statement inventory")
    subprocess.run([sys.executable, str(project / "formal/check_axioms.py"),
                    str(audit), str(example / transcript)], check=True, stdout=subprocess.DEVNULL)
    print(f"{folder}: {len(targets)} kernel declarations verified at {run['head_sha']}.")


def check_archive(root, only_sources):
    archive = root / "05_formalization" / "SL-A13-X06-Lean-v1.3.zip"
    with ZipFile(archive) as z, TemporaryDirectory() as tmp:
        names = z.namelist()
        require(len(names) == len(set(names)), "Duplicate paths in ZIP")
        prefixes = set()
        for name in names:
            path = PurePosixPath(name)
            require(not path.is_absolute() and ".." not in path.parts, f"Unsafe ZIP path {name}")
            prefixes.add(path.parts[0])
        require(len(prefixes) == 1, "The ZIP must have one source root")
        z.extractall(tmp)
        project = Path(tmp) / next(iter(prefixes))
        manifest = parse_manifest((project / "SHA256SUMS").read_text())
        all_files = {p.relative_to(project).as_posix() for p in project.rglob("*") if p.is_file()}
        require(set(manifest) == all_files - {"SHA256SUMS"}, "Internal manifest coverage differs")
        for name, expected in manifest.items():
            require(digest((project / name).read_bytes()) == expected, f"ZIP digest: {name}")
        source = json.loads((project / "source-provenance.json").read_text())
        source_map = source["blobs"]
        for repo_path, oid in source_map.items():
            if repo_path.startswith(".github/workflows/"):
                short = "workflows/" + Path(repo_path).name
            else:
                short = repo_path.removeprefix("private-drafts/dense-vt-spanning-linkage/")
            raw = (project / short).read_bytes()
            value = sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()
            require(value == oid, f"Git blob ID: {short}")
        compare = json.loads((project / "f12/comparator.json").read_text())
        audit = project / "formal/AuditReview.lean"
        audit_targets = re.findall(r"^#print axioms (\S+)$", audit.read_text(), flags=re.M)
        require(len(set(audit_targets)) == len(audit_targets)
                and set(audit_targets) == set(compare["theorem_names"]),
                "Comparator and axiom audit declaration inventories differ")
        subprocess.run([sys.executable, str(project / "f12/stage.py"), str(Path(tmp) / "staged")],
                       check=True)
        if not only_sources:
            runs = json.loads((project / "evidence/verified-runs.json").read_text())
            require(runs["source_revision"] == source["source_revision"],
                    "Evidence and proof source revisions differ")
            for kind in ("kernel", "comparator"):
                run = runs[kind]
                require(run["conclusion"] == "success" and run["head_sha"] == source["source_revision"],
                        "Run did not finish successfully on the certified source")
                raw = (project / "evidence" / run["transcript"]).read_bytes()
                require(digest(raw) == run["sha256"], f"{kind} transcript hash")
            kernel = project / "evidence" / runs["kernel"]["transcript"]
            subprocess.run([sys.executable, str(project / "formal/check_axioms.py"),
                            str(audit), str(kernel)], check=True, stdout=subprocess.DEVNULL)
            log = (project / "evidence" / runs["comparator"]["transcript"]).read_text()
            require(all(marker in log for marker in ("nanoda kernel accepts the solution",
                                                   "Lean default kernel accepts the solution",
                                                   "Your solution is okay!")),
                    "Comparator transcript lacks kernel acceptance")
            check_supplement(project, root, "connector-prism", "ConnectorPrism.lean",
                             "sl-a13-x06-prism.yml", "prism.txt",
                             {"ConnectorPrism.surviving_adj", "ConnectorPrism.clique_prism_example"})
            check_supplement(project, root, "edge-fault", "SL_EdgeFaultRemark.lean",
                             "sl-a13-edge-remark.yml", "edge-fault-axioms.txt",
                             {"DenseVTSpanning.failedStar_card", "DenseVTSpanning.failedStar_blocks_routes",
                              "DenseVTSpanning.review_linear_edge_fault_obstruction"})
            checks = (
                (audit, "review-axioms.txt"),
                (project / "evidence/connector-prism/ConnectorPrism.lean", "prism-axioms.txt"),
                (project / "evidence/edge-fault/SL_EdgeFaultRemark.lean", "edge-fault-axioms.txt"),
            )
            fresh_runs = ["official-run-47118078748"]
            if (root / "02_validation/lean/windows-freeze").is_dir():
                fresh_runs.append("windows-freeze")
            for run_id in fresh_runs:
                fresh = root / "02_validation/lean" / run_id
                require("version 4.35.0," in (fresh / "toolchain.txt").read_text(),
                        f"{run_id}: expected the pinned Lean toolchain")
                for source_file, report in checks:
                    subprocess.run([sys.executable, str(project / "formal/check_axioms.py"),
                                    str(source_file), str(fresh / report)],
                                   check=True, stdout=subprocess.DEVNULL)
                print(f"{run_id}: 15 main + 2 prism + 3 edge-fault declarations.")
        print(f"Proof archive: {len(manifest)} files hashed, {len(audit_targets)} statement names.")
        print("Source revision:", source["source_revision"])


if __name__ == "__main__":
    check_archive(Path(__file__).resolve().parents[1], only_sources=False)
