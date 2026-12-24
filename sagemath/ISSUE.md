**Title:** `matrix(F, ...)` selects an incompatible `Matrix_gfpn_dense` for non-Conway `GF(49)`

## Summary

Dense matrices over a Givaro finite field can return a product that disagrees with
the field's own multiplication when the field was constructed with a non-Conway
modulus. A minimal example is a 1x1 matrix over `GF(49)`.

## Reproducer

```python
R.<x> = GF(7)[]
F.<b> = GF(49, modulus=x^2 + x - 1)
M = matrix(F, [[b]])
assert b*b == 6*b + 1
print(type(M))                 # Matrix_gfpn_dense
print((M*M)[0, 0], b*b)        # b + 4, 6*b + 1 on Sage 10.9
assert (M*M)[0, 0] == b*b     # fails on Sage 10.9
```

The test log also records a 2x2 discrepancy on Sage 10.9
(see `reproduction.txt`; the minimal regression script tests the 1x1 case):

```text
Sage M*M = [6*b + 6, b, 4*b + 3, 2*b + 3]
by hand  = [6*b + 6, b, 6*b + 6, 0]
```

## Controls

`matrix(F, [[b]], sparse=True)` is correct (`Matrix_generic_sparse`). Dense
matrices over default `GF(49)` (Conway modulus) are correct. A non-Conway
`GF(343)` selects `Matrix_generic_dense` and is also correct. The failure in these tests was confined to the MeatAxe-backed dense class with a non-Conway modulus.

## Exhaustive control

For each of the 21 monic irreducible quadratics over GF(7), I checked all 2,401 ordered one-entry products against polynomial reduction. Each of the 20 non-Conway presentations had exactly 1,764 mismatches, all with both operands outside GF(7). The Conway presentation had none. See sage_moduli.py and sage_moduli.txt.

## Environment and status

Reproduced locally on macOS arm64 with SageMath 10.9 (2026-05-04), using the
binary distribution. Full run is in
`reproduction.txt`; the rerunnable check is `regression_test.sage`.

## Initial source diagnosis

The installed `matrix_gfpn_dense.pyx` constructs the MeatAxe matrix with
`FfSetField(fl)`, where `fl` is only `field.order()`, and converts entries with
`x.to_integer()` followed by `FfFromInt()`. MeatAxe's multiplication therefore
uses the field representation selected by order `49`, while Sage's integer
encoding is tied to the user-selected defining polynomial. This supports the representation-mismatch diagnosis; a complete conversion-level
repair still needs maintainer review. See
`source_diagnosis.md` for exact installed-source lines and a proposed fix
direction.

## Workaround

Use `sparse=True`, use the default Conway modulus, or select a generic matrix
backend. Do not silently use a workaround as evidence that the dense backend is
correct.


## Temporary module test

`sage -python patched_module_import_validation.py` loads a patched copy of the complete matrix_space module. Default calls gave zero mismatches against polynomial reduction in 50,421 GF(49) products, down from 35,280. Across 281 presentations of nine odd extension-field orders below 256, all 843 selected 2x2 products agreed with scalar arithmetic. Passing the actual Matrix_gfpn_dense class explicitly still gave u + 4 instead of 6*u + 1. This fallback may cost performance. No installed source was changed. Full Sage CI and other versions remain untested.
