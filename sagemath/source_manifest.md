# Pinned inspection manifest

Installed Sage: 10.9 (2026-05-04), macOS arm64.

Read-only source files inspected:

* `sage/matrix/matrix_gfpn_dense.pyx`, SHA-256
  `75721c60c99a9296c9181a3eb14827417ac6c592c30763f81a23ca4b8e9ef0ed`
* `sage/matrix/matrix_space.py`, SHA-256
  `e234c7c4a6eb4673704d98d020f215ce3e2eeffdfae9b623731254425860d996`

The proposed hunk is against the latter file's default finite-field branch
(around line 228). It is not applied to the installation. The patched Python factory is compiled
and exercised in isolation; no Sage rebuild or full Sage CI has been run. `regression_expected_failure.txt` records the intentional failing
dense assertion; `fallback_probe.txt` records the passing explicit generic
backend control.

## Temporary module test

`sage -python patched_module_import_validation.py` loads a patched copy of the complete matrix_space module. Default calls gave zero mismatches against polynomial reduction in 50,421 GF(49) products, down from 35,280. Across 281 presentations of nine odd extension-field orders below 256, all 843 selected 2x2 products agreed with scalar arithmetic. Passing the actual Matrix_gfpn_dense class explicitly still gave u + 4 instead of 6*u + 1. This fallback may cost performance. No installed source was changed. Full Sage CI and other versions remain untested.
