"""Replay the Beal (3,5,5) refinement in a new directory. Python 3.9+."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess

BASE = "25d68c071b4859f800ddbe07a3d51f37830104d2"
HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("destination", type=Path, help="new directory, never overwritten")
parser.add_argument("--repo", type=Path, help="existing openai/math Git object source")
parser.add_argument("--packages", type=Path, help="reuse matching external Lake packages only")
parser.add_argument("--prepare-only", action="store_true", help="stop before invoking Lean")
args = parser.parse_args()
root = args.destination.resolve()
root.mkdir(parents=True, exist_ok=False)
work = root / "tree"
work.mkdir()
lean = work / "lean"
env = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "ELAN_TOOLCHAIN"):
    env.pop(key, None)
env.setdefault("LEAN_NUM_THREADS", "3")

def check(ok, message):
    if not ok:
        raise SystemExit(message)

def run(*cmd, cwd=work, **kwargs):
    return subprocess.run(cmd, cwd=cwd, env=env, check=True, **kwargs)

def logged(name, *cmd):
    print("Running", *cmd, flush=True)
    with (root / name).open("w") as log:
        try:
            run(*cmd, cwd=lean, stdout=log, stderr=subprocess.STDOUT)
        except subprocess.CalledProcessError:
            raise SystemExit("Failed. Inspect " + str(root / name))
    return (root / name).read_text()

mods = set((HERE / "replay/modules.txt").read_text().splitlines())
check(len(mods) == 924, "Unexpected module inventory")
paths = ["lean/" + m.replace(".", "/") + ".lean" for m in sorted(mods)]
run("git", "init", "-q")
if args.repo:
    repo = args.repo.resolve()
    gitdir = run("git", "-C", repo, "rev-parse", "--absolute-git-dir", capture_output=True, text=True).stdout.strip()
    source = ["git", "--git-dir=" + gitdir, "--work-tree=" + str(work)]
else:
    run("git", "remote", "add", "origin", "https://github.com/openai/math.git")
    run("git", "config", "remote.origin.promisor", "true")
    run("git", "config", "remote.origin.partialclonefilter", "blob:none")
    run("git", "fetch", "--depth=1",
        "--filter=blob:none", "--no-tags", "origin", BASE)
    # Batch the missing blobs to avoid a separate network request per file.
    listing = run("git", "ls-tree", "-r", BASE, "lean/OAI", capture_output=True, text=True).stdout
    blobs = {line.split("\t", 1)[1]: line.split()[2] for line in listing.splitlines()}
    run("git", "fetch", "--no-tags", "--no-write-fetch-head", "--stdin", "origin",
        input=("\n".join(blobs[path] for path in paths)+"\n").encode())
    source = ["git"]
# Use a private index, even when reading objects from an existing checkout.
env["GIT_INDEX_FILE"] = str(root / "source.index")
run(*source, "restore", "--source=" + BASE, "--worktree", "--pathspec-from-file=-",
    input=("\n".join(paths)+"\n").encode())
del env["GIT_INDEX_FILE"]
patch = HERE / "extension.patch"
run("git", "apply", "--check", "--whitespace=error", patch)
run("git", "apply", "--whitespace=error", patch)
run("git", "apply", "--reverse", "--check", patch)
expected = (HERE / "replay/sources.sha256").read_text()
actual = "".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.relative_to(lean).as_posix()+"\n"
                 for p in sorted((lean / "OAI").rglob("*.lean")))
check(expected == actual, "Patched source mismatch")
for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain", "Audit.lean", "Final.lean"):
    shutil.copyfile(HERE / "replay" / name, lean / name)
print("All 924 patched source files match the audited tree.", flush=True)
if args.prepare_only:
    raise SystemExit(0)
if args.packages:
    (lean / ".lake").mkdir()
    (lean / ".lake/packages").symlink_to(args.packages.resolve(strict=True), target_is_directory=True)
else:
    run("lake", "exe", "cache", "get", cwd=lean)
check(not (lean / ".lake/build/lib/lean/OAI").exists(), "Pre-existing OAI outputs")
version = logged("version.log", "lake", "env", "lean", "--version")
check("version 4.34.1," in version, "Unexpected Lean version")
log = logged("build.log", "lake", "build", "OAI.NumberTheory.Beal.Main")
lib = lean / ".lake/build/lib/lean"
compiled = {".".join(p.relative_to(lib).with_suffix("").parts) for p in (lib/"OAI").rglob("*.olean")}
events = set(re.findall(r"Built (OAI[.\w]+) ", log))
check(compiled == mods == events, "Build inventory differs. Inspect build.log")
audit = logged("lemmas.log", "lake", "env", "lean", "Audit.lean")
audit += logged("final.log", "lake", "env", "lean", "Final.lean")
for name in ("Pair.bound377","Pair.bothSeven","Pair.sum_ge_five","Pair.bound375_direct","Pair.bound355_refined", "Pair.sum355_refined", "Pair.bound355_fractional", "Pair.sum355_fractional", "Pair.bound355", "conjecture"):
    line = "'OAI.NumberTheory.Beal." + name + "' depends on axioms: [propext, Classical.choice, Quot.sound]"
    check(line in audit.splitlines(), "Unexpected audit for " + name)
print(audit + "PASS — 924 modules and ten axiom checks.")
