"""Validate the fallback against a temporary patched copy, never installed Sage."""
import ast
import sys
from sage.all import *
import sage.matrix.matrix_space as original

tree = ast.parse(open(sys.argv[1]).read())
node = next(n for n in tree.body
            if isinstance(n, ast.FunctionDef) and n.name == "get_matrix_class")
ns = dict(original.__dict__)
exec(compile(ast.Module(body=[node], type_ignores=[]), sys.argv[1], "exec"), ns)
get = ns["get_matrix_class"]
R = PolynomialRing(GF(7), "x")
x = R.gen()
F = GF(49, modulus=x**2+x-1, name="b")
b = F.gen()
G = GF(49)
assert get(F, 2, 2, False, None).__name__ == "Matrix_generic_dense"
assert get(G, 2, 2, False, None).__name__ == "Matrix_gfpn_dense"
C = get(F, 2, 2, False, None)
A = matrix(F, [[1,b], [2+b,-1]], implementation=C)
B = matrix(F, [[b,2], [1-b,3]], implementation=C)
P = A*B
assert all(P[i,j] == sum(A[i,k]*B[k,j] for k in range(2))
           for i in range(2) for j in range(2))
U = matrix(F, 2, 3, [1,b,2, 3,1-b,b+1], implementation=C)
V = matrix(F, 3, 2, [b,1, 2,3, 1-b,b+2], implementation=C)
W = U*V
assert all(W[i,j] == sum(U[i,k]*V[k,j] for k in range(3))
           for i in range(2) for j in range(2))
print("patched factory AST validation: PASS")
print("custom GF49:", C.__name__, "is_conway=", F.is_conway())
print("default GF49:", get(G, 2, 2, False, None).__name__,
      "is_conway=", G.is_conway())
print("2x2 and 2x3*3x2 scalar oracles: PASS")
