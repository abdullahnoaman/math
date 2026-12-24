# Clean verification

A clean Lean 4.34.1 build compiled all 924 OpenAI modules required by Beal.Main, with cached external dependencies. All 924 source digests matched. Nine local declarations and the final theorem reported only propext, Classical.choice and Quot.sound. See clean.log for the verifier transcript, build.log for individual compile events, version.log for the toolchain and lemmas.log and final.log for the audits. See the parent README for replay instructions.
