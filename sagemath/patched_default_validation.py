"""Fresh-process validation of the fallback with ordinary ``matrix(...)`` calls.

Run this file with ``sage -python``.  It copies and patches the installed
``matrix_space.py`` under a temporary directory, then installs only the
patched ``get_matrix_class`` function in the already-imported module.  The
override is restored before exit; no Sage installation files are modified.
"""
from pathlib import Path
import ast
import hashlib
import shutil
import subprocess
import tempfile

from sage.all import GF, PolynomialRing, matrix
import sage.matrix.matrix_space as matrix_space

HERE = Path(__file__).resolve().parent
EXPECTED_SOURCE = "e234c7c4a6eb4673704d98d020f215ce3e2eeffdfae9b623731254425860d996"


def patched_function(source_path):
    tree = ast.parse(source_path.read_text())
    node = next(n for n in tree.body
                if isinstance(n, ast.FunctionDef) and n.name == "get_matrix_class")
    return compile(ast.Module(body=[node], type_ignores=[]), str(source_path), "exec")


def check_product(F, A, B):
    P = A * B
    return all(P[i, j] == sum(A[i, k] * B[k, j] for k in range(A.ncols()))
               for i in range(A.nrows()) for j in range(B.ncols()))


source = Path(matrix_space.__file__)
assert hashlib.sha256(source.read_bytes()).hexdigest() == EXPECTED_SOURCE
with tempfile.TemporaryDirectory(prefix="sage-gf49-default-") as directory:
    root = Path(directory)
    target = root / "src/sage/matrix/matrix_space.py"
    target.parent.mkdir(parents=True)
    shutil.copyfile(source, target)
    patch = HERE / "matrix_space_fallback.patch"
    subprocess.run(["git", "apply", "--check", str(patch)], cwd=root, check=True)
    subprocess.run(["git", "apply", str(patch)], cwd=root, check=True)

    old = matrix_space.get_matrix_class
    namespace = dict(matrix_space.__dict__)
    exec(patched_function(target), namespace)
    matrix_space.get_matrix_class = namespace["get_matrix_class"]
    try:
        R = PolynomialRing(GF(7), "x")
        x = R.gen()
        checked = 0
        for a in range(7):
            for c in range(7):
                f = x**2 + a*x + c
                if not f.is_irreducible():
                    continue
                F = GF(49, "b", modulus=f)
                b = F.gen()
                elems = {(i, j): F(i) + j*b for i in range(7) for j in range(7)}
                # No implementation argument: this is the public default path.
                selected = matrix_space.get_matrix_class(F, 1, 1, False, None)
                assert selected.__name__ == ("Matrix_gfpn_dense" if F.is_conway()
                                             else "Matrix_generic_dense")
                mats = {key: matrix(F, [[value]]) for key, value in elems.items()}
                assert type(mats[(0, 1)]).__name__ == ("Matrix_gfpn_dense" if F.is_conway()
                                                       else "Matrix_generic_dense")
                bad = 0
                for (i, j), M in mats.items():
                    for (u, v), N in mats.items():
                        expected = elems[((i*u - c*j*v) % 7,
                                         (i*v + j*u - a*j*v) % 7)]
                        bad += (M * N)[0, 0] != expected
                assert bad == 0, (f, bad)
                checked += 1
        assert checked == 21

        # Controls: Conway keeps MeatAxe, sparse remains generic, and GF(343) exceeds the order cutoff
        # and already uses the generic dense backend.
        G = GF(49, "g")
        g = G.gen()
        assert G.is_conway()
        assert type(matrix(G, [[g]])).__name__ == "Matrix_gfpn_dense"
        assert (matrix(G, [[g]]) * matrix(G, [[g]]))[0, 0] == g*g
        F = GF(49, "s", modulus=x**2 + x - 1)
        s = F.gen()
        assert type(matrix(F, [[s]], sparse=True)).__name__ == "Matrix_generic_sparse"
        S = PolynomialRing(GF(7), "y")
        y = S.gen()
        H = GF(343, "h", modulus=y**3 + 6*y + 5)
        h = H.gen()
        assert type(matrix(H, [[h]])).__name__ == "Matrix_generic_dense"
        A = matrix(F, [[1, s], [2+s, -1]])
        B = matrix(F, [[s, 2], [1-s, 3]])
        assert check_product(F, A, B)
        print("temporary patched module override: PASS")
        print("ordinary matrix(F, ...) default dispatch: PASS")
        print("all 21 irreducible GF(49) moduli: PASS")
        print("controls (Conway, sparse, GF(343), 2x2 oracle): PASS")
    finally:
        matrix_space.get_matrix_class = old

assert hashlib.sha256(source.read_bytes()).hexdigest() == EXPECTED_SOURCE
print("installed matrix_space.py unchanged: PASS")
