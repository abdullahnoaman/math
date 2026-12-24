"""Import the complete patched matrix_space module in a fresh Sage process.

This is separate from ``patched_default_validation.py``: the canonical module
is loaded from temporary patched source before ``sage.all`` is imported.
"""
from pathlib import Path
import hashlib
import importlib.util
import shutil
import subprocess
import sys
import tempfile
from itertools import product

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

EXPECTED = "e234c7c4a6eb4673704d98d020f215ce3e2eeffdfae9b623731254425860d996"
BUNDLE = Path(__file__).resolve().parent
spec = importlib.util.find_spec("sage.matrix.matrix_space")
assert spec and spec.origin
installed = Path(spec.origin)
assert hashlib.sha256(installed.read_bytes()).hexdigest() == EXPECTED

with tempfile.TemporaryDirectory(prefix="sage-gf49-module-") as directory:
    root = Path(directory) / "src"
    tree = root / "sage/matrix/matrix_space.py"
    tree.parent.mkdir(parents=True)
    shutil.copyfile(installed, tree)
    subprocess.run(["git", "apply", str(BUNDLE / "matrix_space_fallback.patch")],
                   cwd=directory, check=True, stdout=subprocess.PIPE,
                   stderr=subprocess.PIPE)
    module_spec = importlib.util.spec_from_file_location("sage.matrix.matrix_space", tree)
    module = importlib.util.module_from_spec(module_spec)
    sys.modules["sage.matrix.matrix_space"] = module
    import sage.matrix as matrix_package
    matrix_package.matrix_space = module
    module_spec.loader.exec_module(module)

    from sage.all import GF, PolynomialRing, matrix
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
            M = matrix(F, [[b]])
            assert type(M).__name__ == ("Matrix_gfpn_dense" if F.is_conway()
                                        else "Matrix_generic_dense")
            assert (M*M)[0, 0] == b*b
            vals = {(i,j): F(i)+j*b for i in range(7) for j in range(7)}
            mats = {key: matrix(F, [[value]]) for key,value in vals.items()}
            for (i,j),U in mats.items():
                for (u,v),V in mats.items():
                    expected = vals[((i*u-c*j*v)%7, (i*v+j*u-a*j*v)%7)]
                    assert (U*V)[0,0] == expected, (f,i,j,u,v)
            checked += 1
    assert checked == 21
    print("complete patched matrix_space import: PASS")
    print("ordinary matrix(F, ...) over all 21 GF(49) moduli: PASS")

    print("GF(49) polynomial-reduction oracle: 50,421/50,421 passed")
    # All odd nonprime field orders below 256. Generator tests only here.
    for p,n in [(3,2),(3,3),(3,4),(3,5),(5,2),(5,3),(7,2),(11,2),(13,2)]:
        S = PolynomialRing(GF(p), "x")
        counts = [0,0]
        for coeff in product(range(p),repeat=n):
            f = S(list(coeff)+[1])
            if not f.is_irreducible():
                continue
            F = GF(p**n, "v", modulus=f)
            v = F.gen()
            A = matrix(F, [[v,1],[1,v+1]])
            B = matrix(F, [[1,v],[v,1]])
            is_conway = bool(F.is_conway())
            counts[int(is_conway)] += 1
            assert type(A).__name__ == ("Matrix_gfpn_dense" if is_conway else "Matrix_generic_dense")
            for U,V in ((A,A),(A,B),(B,A)):
                C=U*V
                for row in range(2):
                    for col in range(2):
                        assert C[row,col] == sum(U[row,k]*V[k,col] for k in range(2)), (p,n,f)
        print("GF(%s): %s non-Conway, %s Conway; three 2x2 products per modulus passed" %
              (p**n, *counts))
        assert counts[1] == 1
    F = GF(49,"u",modulus=x**2+x-1)
    u = F.gen()
    from sage.matrix.matrix_gfpn_dense import Matrix_gfpn_dense
    explicit = matrix(F, [[u]], implementation=Matrix_gfpn_dense)
    print("Explicit MeatAxe bypass: generator square", (explicit*explicit)[0,0], "expected", u*u)
    assert type(explicit).__name__ == "Matrix_gfpn_dense"
    assert (explicit*explicit)[0,0] != u*u
assert hashlib.sha256(installed.read_bytes()).hexdigest() == EXPECTED
print("installed matrix_space.py unchanged: PASS")
