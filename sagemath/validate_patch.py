"""Run using sage -python validate_patch.py. Installed Sage is read-only."""
from pathlib import Path
import hashlib
import shutil
import subprocess
import sys
import tempfile
import sage.matrix.matrix_space as original

bundle = Path(__file__).resolve().parent
source = Path(original.__file__)
expected = "e234c7c4a6eb4673704d98d020f215ce3e2eeffdfae9b623731254425860d996"
if hashlib.sha256(source.read_bytes()).hexdigest() != expected:
    raise SystemExit("Source differs from pinned Sage 10.9; review patch before testing.")
with tempfile.TemporaryDirectory(prefix="sage-gf49-review-") as directory:
    root = Path(directory)
    target = root / "src/sage/matrix/matrix_space.py"
    target.parent.mkdir(parents=True)
    shutil.copyfile(source, target)
    patch = str(bundle / "matrix_space_fallback.patch")
    subprocess.run(["git", "apply", "--check", patch], cwd=root, check=True)
    subprocess.run(["git", "apply", patch], cwd=root, check=True)
    print("Pinned-source hash and patch application: PASS", flush=True)
    subprocess.run([sys.executable, str(bundle / "factory_validation.py"), str(target)], check=True)
assert hashlib.sha256(source.read_bytes()).hexdigest() == expected
print("Installed source unchanged: PASS")
