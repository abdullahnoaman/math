# Sage GF(49) matrix regression

[Read the paper](paper/SageMath.pdf) · [LaTeX source](paper/SageMath.tex)

This package documents a reproducible SageMath 10.9 regression for dense
matrices over `GF(49, modulus=x^2+x-1)`: the MeatAxe-backed
`Matrix_gfpn_dense` product can disagree with the field multiplication. Sparse,
generic, and Conway-field controls are included.

## Exact scope

The proposed `matrix_space_fallback.patch` routes non-Conway finite fields to
`Matrix_generic_dense`. It is a mitigation, not a conversion-level repair: an
explicit `implementation="meataxe"` request remains outside scope. The patch
has only been applied to temporary source copies. No installed Sage files were
changed. The default factory path is validated exhaustively for all 21 monic
irreducible quadratics over `GF(7)`, including the Conway presentation, with
Conway, sparse, `GF(343)`, and 2x2 controls.

## Reproduce

On a matching Sage 10.9 installation, run:

```sh
sage regression_test.sage       # expected failure on the unpatched source
sage -python validate_patch.py  # isolated patch/factory validation
sage -python patched_default_validation.py
sage -python patched_module_import_validation.py
```

The expected failure is evidence of the regression, not a fixed-build test.
`source_manifest.md` pins the inspected source hashes, `source_diagnosis.md`
explains the representation mismatch, and `patch_validation.log` records the
isolated validation. The package contains no machine-specific installation or
personal repository path.

## Exhaustive tests

The two `patched_*validation.py` scripts run in fresh Sage processes. The first
temporarily overrides only `get_matrix_class`; the second imports the complete
patched `matrix_space.py` through the canonical module name before importing
`sage.all`. Both use ordinary `matrix(F, ...)` calls (no implementation
argument). Their logs are `patched_default_validation.log` and
`patched_module_import_validation.log`.

`sage_all_pairs.py` and `sage_moduli.py` remain useful unpatched reproductions;
the latter uses polynomial reduction as its oracle and enumerates 21 moduli.
No full Sage source build was attempted: this release contains a patch and
tests, not a complete Sage source checkout or build dependency lockfile.
Accordingly, no build, SageCI run, latest-release check, duplicate search, or
maintainer review is claimed.

## License scope

The Apache license applies to original text and scripts. SageMath source and patch context retain upstream GPL terms and notices. See source_manifest.md for the tested source hashes.

## Temporary module test

`sage -python patched_module_import_validation.py` loads a patched copy of the complete matrix_space module. Default calls gave zero mismatches against polynomial reduction in 50,421 GF(49) products, down from 35,280. Across 281 presentations of nine odd extension-field orders below 256, all 843 selected 2x2 products agreed with scalar arithmetic. Passing the actual Matrix_gfpn_dense class explicitly still gave u + 4 instead of 6*u + 1. This fallback may cost performance. No installed source was changed. Full Sage CI and other versions remain untested.
