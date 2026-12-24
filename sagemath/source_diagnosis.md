# Source diagnosis (SageMath 10.9, read-only inspection)

Installed source: SageMath 10.9's `sage/matrix/matrix_gfpn_dense.pyx` from the
pinned installation described in `source_manifest.md`. The local installation
path is intentionally omitted from this public package.

Relevant lines in the installed file:

* Lines 73–161 define `FieldConverter_class`. `field_to_fel` returns
  `FfFromInt(x.to_integer())` (line 161), while `fel_to_field` returns
  `self.field(FfToInt(x))` (line 128).
* Lines 426–434 in `Matrix_gfpn_dense.__init__` allocate the MeatAxe matrix and
  call `FfSetField(fl)` with `fl = ma.base.order()` before inserting converted
  entries.
* Lines 1344–1369 implement `_multiply_classical` by calling `MatMul`; lines
  1372–1407 implement the Strassen path with `MatMulStrassen`. Neither path
  receives the Sage defining polynomial.

The same design was observed in Sage's public develop source:
<https://github.com/sagemath/sage/blob/develop/src/sage/matrix/matrix_gfpn_dense.pyx>.
This scan is not proof that no fix exists in another branch or issue.

For `F = GF(49, modulus=x^2+x-1)`, Sage reports `b*b = 6*b+1`, whereas the
MeatAxe-backed matrix computes `b+4`. The sparse backend computes the former.
The proposed fallback in `matrix_space_fallback.patch` routes non-Conway fields
to `Matrix_generic_dense`; it applies only to a temporary source copy and does
not address an explicitly forced MeatAxe backend.

## Temporary module test

`sage -python patched_module_import_validation.py` loads a patched copy of the complete matrix_space module. Default calls gave zero mismatches against polynomial reduction in 50,421 GF(49) products, down from 35,280. Across 281 presentations of nine odd extension-field orders below 256, all 843 selected 2x2 products agreed with scalar arithmetic. Passing the actual Matrix_gfpn_dense class explicitly still gave u + 4 instead of 6*u + 1. This fallback may cost performance. No installed source was changed. Full Sage CI and other versions remain untested.
