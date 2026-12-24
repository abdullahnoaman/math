# math

Research in number theory, arithmetic geometry, and formal verification using Lean. All for the love of it.

Abdullah Noaman · 24 December 2026 · AI-assisted research and Lean development

Each project is separate. The PDFs are working papers for independent review. No endorsement, acceptance or priority is claimed.

| Start here | Evidence and limits |
|---|---|
| [Beal paper](beal/paper/Beal.pdf) · [Lean change](beal/extended/) | Against OpenAI's pinned proof. Uniform sum bound, 95-bit seven-full estimate and smaller finite verification. [Clean build and ten axiom checks](beal/extended/clean/). |
| [Manuscript calculations](beal/manuscript/) | Conditional 56.69-bit bound, unstable-profile shortcut and determinant argument. Run the two Python scripts from this folder. |
| [Spectral work](beal/spectral/) | Proposed 4.486 coefficient, optimal coefficient for OpenAI’s (5.4), sharper stabilization and precision. Standalone Lean estimates use manuscript hypotheses. |
| [Witt calculations](beal/witt/REVIEW.md) | Four-digit concrete example, finite-depth scalar colength and exact quotient filtration. Normalized length theory remains external. |
| [Sahoo note](sahoo/paper/Sahoo.pdf) · [certificates](sahoo/) | Two proposed corrections to the application of hypotheses in v1. Class-number inputs are explicit. |
| [SageMath report](sagemath/paper/SageMath.pdf) · [reproducer](sagemath/) | SageMath 10.9, all 21 quadratic moduli over GF(7), proposed isolated fallback. |

## What changed in the Beal proof?

For the cube branch with both other exponents at least seven, the height bound drops from 102 to 95 bits. This removes 74.61% of candidate positive base pairs before sieving. No runtime speedup is claimed. The spectral and Witt calculations are separate from the compiled proof.

## Reproduce the results

Check the snapshot from the repository root with `shasum -a 256 -c SHA256SUMS`. Follow the project instructions for [Beal](beal/README.md), [Sahoo](sahoo/README.md) and [SageMath](sagemath/README.md). Each Lean project has its own toolchain. To rebuild a paper, run Tectonic on its main TeX file inside its paper directory.

See [licensing and attribution](ATTRIBUTION.md) for reuse terms and upstream sources.
