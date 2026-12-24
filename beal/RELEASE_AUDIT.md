# Verification scope

The four-file change in extended/ targets OpenAI revision 25d68c071b4859f800ddbe07a3d51f37830104d2. A clean Lean 4.34.1 build compiled all 924 OpenAI modules required by Beal.Main, with cached external dependencies. All 924 source digests matched. Nine local declarations and the final theorem reported only propext, Classical.choice and Quot.sound. See extended/clean/ for logs. The spectral and Witt projects are separate. See NOTICE for attribution.
