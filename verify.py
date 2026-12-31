#!/usr/bin/env python3
"""Build and replay the Lean formalization of arXiv:2611.01004v3."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parent
LOG = ROOT / ".lake" / "verification"
PDF = "b8251e1c8648c3597bb3c14aac1eb35e350824450ca94fdea75436f3965a1357"
LEAN = "819816b2e0a3bf405af45ae5c7af2491d8f5bee6"
LOCK = "b15bc8363333d2c9ae38f39dc1db4e493c9b5019613408adb4b49412decfa90b"
NUMBERED = "0b3ad1a1167c3354e0187fdd7e063a37c2777b704e5e03525bfe8c4406e01d9b"


def require(condition, message):
    if not condition:
        raise SystemExit("FAIL " + message)


def say(*args):
    print(time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), *args, flush=True)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(path, *args):
    return subprocess.check_output(["git", "-C", str(path), *args], text=True).strip()


def dependencies(packages, fetch):
    """Fetch just the locked commits. Never reset or remove an existing checkout."""
    base = ROOT / ".lake" / "packages"
    base.mkdir(parents=True, exist_ok=True)
    for p in reversed(packages):
        name, rev, url = p["name"], p["rev"], p["url"]
        dest = base / name
        if not dest.exists() and fetch:
            say("Fetching", name, rev)
            with tempfile.TemporaryDirectory(dir=base) as tmp:
                src = Path(tmp) / name
                src.mkdir()
                git(src, "init", "-q")
                git(src, "remote", "add", "origin", url)
                # A stalled connection should not hold the build indefinitely.
                for attempt in range(3):
                    if attempt:
                        say("Retrying", name, "after a failed download")
                    rc = subprocess.call([
                        "git", "-C", str(src), "-c", "http.version=HTTP/1.1",
                        "-c", "http.lowSpeedLimit=1", "-c", "http.lowSpeedTime=90",
                        "fetch", "--no-tags", "--depth=1", "origin", rev])
                    if rc == 0:
                        break
                require(rc == 0, "could not fetch " + name + ". Retry after reconnecting.")
                git(src, "checkout", "-q", "--detach", rev)
                src.rename(dest)
        require((dest / ".git").exists(), "missing dependency " + name)
        require(git(dest, "rev-parse", "HEAD") == rev, "wrong commit in " + name)
        require(not git(dest, "status", "--porcelain", "--untracked-files=normal"),
                "modified dependency " + name + ". Use a clean checkout.")
    say("PASS", len(packages), "pinned dependency revisions and working trees")


def run(label, *cmd):
    path = LOG / (label + ".log")
    say("Running", *cmd, "—", path.relative_to(ROOT))
    with path.open("wb") as out:
        if label == "build":
            last = time.monotonic()
            with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
                for raw in proc.stdout:
                    out.write(raw)
                    if b" Built " in raw and time.monotonic() - last >= 120:
                        say(raw.decode("utf-8", errors="replace").strip())
                        last = time.monotonic()
        else:
            proc = subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT)
    text = path.read_text(encoding="utf-8", errors="replace")
    if proc.returncode or "sorryAx" in text or "declaration uses 'sorry'" in text:
        print(text[-4000:], flush=True)
        raise SystemExit("FAIL see " + str(path))
    say("PASS", label)
    return text


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pdf", type=Path, help="also check the exact arXiv v3 PDF")
    args = parser.parse_args()
    if args.pdf:
        require(digest(args.pdf) == PDF, "the supplied PDF differs from arXiv:2611.01004v3")
        say("PASS PDF", PDF)
    os.chdir(ROOT)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        os.environ.pop(key, None)
    os.environ["MATHLIB_NO_CACHE_ON_UPDATE"] = "1"
    os.environ.setdefault("LEAN_NUM_THREADS", "5")
    try:
        import resource
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        stack = 65520 * 1024
        if hard != resource.RLIM_INFINITY:
            stack = min(stack, hard)
        if soft != resource.RLIM_INFINITY and soft < stack:
            resource.setrlimit(resource.RLIMIT_STACK, (stack, hard))
    except (ImportError, OSError, ValueError):
        pass
    for command in ("git", "lean", "lake"):
        require(shutil.which(command), "missing " + command)
    lock = ROOT / "lake-manifest.json"
    require(digest(lock) == LOCK, "lake-manifest.json differs from the v3 lockfile")
    packages = json.loads(lock.read_text(encoding="utf-8"))["packages"]
    LOG.mkdir(parents=True, exist_ok=True)
    version = run("toolchain", "lean", "--version").strip()
    require("version 4.33.1," in version and LEAN in version, "expected the official Lean 4.33.1")
    say(version)
    dependencies(packages, fetch=True)
    build = run("build", "lake", "build")
    say("Build warnings:", sum(line.startswith("warning:") for line in build.splitlines()))
    sources = [p for p in ROOT.glob("*.lean") if p.name != "lakefile.lean"]
    for folder in ("HFM", "V3", "V3Local", "Verification"):
        sources.extend((ROOT / folder).rglob("*.lean"))
    for src in sources:
        obj = ROOT / ".lake/build/lib/lean" / src.relative_to(ROOT).with_suffix(".olean")
        require(obj.is_file(), "module missing from build: " + str(src))
    say("PASS", len(sources), "Lean modules built")
    run("numbered", "lake", "env", "lean", "Verification/NumberedPaperAudit.lean")
    require(digest(LOG / "numbered.log") == NUMBERED, "unexpected numbered theorem output")
    say("PASS 33 numbered results and 19 supporting declarations")
    check = run("checks", "lake", "env", "lean", "Verification.lean")
    for marker in ("PASS both equivalences", "PASS no project-local unsafe",
                   "PASS expanded type contains 0 project constants",
                   "PASS RVP.theorem_1_1 verified for arXiv:2611.01004v3"):
        require(marker in check, "missing verification output: " + marker)
    require(check.count("PASS identical types for ") == 8, "missing intermediate type checks")
    for line in check.replace(",\n ", ", ").splitlines():
        if line.startswith(("RAW ", "PASS RVP.", "PASS expanded type")):
            print(line, flush=True)
    replay = run("replay", "lake", "env", "leanchecker", "--fresh", "-v", "Verification")
    require("replaying Verification with --fresh" in replay, "missing kernel replay")
    dependencies(packages, fetch=False)
    require(digest(lock) == LOCK, "lockfile changed during build")
    print("PASS arXiv:2611.01004v3 / RVP.theorem_1_1 / fresh kernel replay", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as exc:
        sys.exit("FAIL " + str(exc))
