# Al-Khawwām Lean work

This repository preserves the Lean 4 (`v4.34.1`) formalization and
verification evidence for Ibn al-Khawwām's 1277 CE Problems 26 and 27:
deciding existence of positive rational solutions to `x^3 + y^2 = n` and
`x^3 + y^3 = n` given `n : ℚ` with `0 < n`.

## Completed exact-source Lean 4.34.1 integration (2026-12-20)

All **72 exact, byte-for-byte unmodified committed `.lean` modules** (the 69
local modules from `verification/plan.json` excluding the standalone duplicate
`Martin21.lean`, plus `KhawwamIntegrated.lean`, `KhawwamBSD.lean`, and
`FinalIntegrationAudit.lean`; all hashes matching `SOURCE_SHA256SUMS` 100%)
compiled cleanly with exit code `0` under pinned Lean `v4.34.1`
(`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` against the full upstream closure in
[openai/math at `82134501e62799757b9ca899d24403885c3dd1bf`](https://github.com/openai/math/commit/82134501e62799757b9ca899d24403885c3dd1bf)
(`OAI.NumberTheory.RankCircuits.LT.Coda`, `OAI.NumberTheory.BSD.RADCOM`, and
`OAI.NumberTheory.BSD.WeakBSD`; `23,635` Lake jobs up-to-date, and
`lake env leanchecker OAI.NumberTheory.BSD.WeakBSD` exited `0`) on an x86\_64
Linux host with `vm.max_map_count = 1048576` (zero `module`-mode edits needed):

- `OldestOpen.Khawwam.Abel.answer26_correct (n : ℚ) (hn : 0 < n) : answer26 n hn = true ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 2 = n`
- `OldestOpen.Khawwam.Abel.answer27_correct (n : ℚ) (hn : 0 < n) : answer27 n hn = true ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = n`
- Audited axioms (`#print axioms`) for `WeierstrassCurve.Affine.Rat.weakBSD`,
  `OAI.NumberTheory.BSD.RADCOM.main`, `OAI.NumberTheory.RankCircuits.LT.modularity`,
  `OldestOpen.Khawwam.Abel.atlas_input`, `OldestOpen.Khawwam.Abel.answer26_correct`,
  and `OldestOpen.Khawwam.Abel.answer27_correct`:
  **`[propext, Classical.choice, Quot.sound]` only** (zero `sorry`, zero custom axioms).
- Static hygiene scan across all 81 local `.lean` files: **0 code occurrences**
  of `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, or `native_decide`.
- Full exact logs: [`verification/logs/KhawwamIntegrated.log`](verification/logs/KhawwamIntegrated.log),
  [`verification/logs/KhawwamBSD.log`](verification/logs/KhawwamBSD.log),
  [`verification/logs/FinalIntegrationAudit.log`](verification/logs/FinalIntegrationAudit.log),
  [`verification/logs/OAI_WeakBSD_Audit.log`](verification/logs/OAI_WeakBSD_Audit.log),
  and [`verification/final-integration-receipt.json`](verification/final-integration-receipt.json).

## Honest verification scope and current limits

1. **Verification scope:** The completed check above is an ordinary Lean
   `v4.34.1` compilation and `#print axioms` audit (plus
   `lake env leanchecker OAI.NumberTheory.BSD.WeakBSD`).
2. **Upstream review status:** OpenAI's `openai/math` catalog
   (`lean/formalization.yaml`) currently lists the upstream BSD formalization as
   `review: status: unchecked`, and the upstream manuscript has not yet been
   peer-reviewed.
3. **Computability is a compiler fact, not an internal theorem:** Lean compiles
   `answer26`, `answer27`, and the runtime path without `noncomputable`, using
   `OAI.NumberTheory.BSD.RADCOM.main` purely in `Prop` to justify termination of
   `Nat.find`. No internal `ComputablePred` theorem has yet been proved.
4. **End-to-end execution not yet completed:** `FinalIntegrationSmoke.lean`
   loads cleanly on a Linux host with `vm.max_map_count = 1048576`, but each
   stage `k` of `raceDecide` evaluates the `O(D)` rational Mellin probe before
   reaching the witness index, making bytecode `#eval` prohibitively slow even
   for `n = 3/8`. No running-time bound is proved, and the decision procedure
   has not yet been run end to end.
5. **Preserved archival source headers:** Several `.lean` source files (e.g.,
   `KhawwamNonzeroRace.lean`, `PositiveSearch.lean`) retain their original
   historical draft comments (such as "has NOT been Lean-compiled") verbatim so
   that every local file's SHA-256 continues to match `SOURCE_SHA256SUMS`.

## Exact dependency references and reproduction

- **Lean:** `leanprover/lean4:v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`).
- **Mathlib:** `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- **Upstream BSD & modularity:** [openai/math at
  `82134501e62799757b9ca899d24403885c3dd1bf`](https://github.com/openai/math/commit/82134501e62799757b9ca899d24403885c3dd1bf).
- **Standalone reproduction note:** This repository's `lakefile.toml` declares
  only Mathlib and does not vendor the full `openai/math` tree (`RADCOM`,
  `WeakBSD`, `LT.Coda`). To reproduce the full build:
  1. Check out `openai/math` at `82134501e62799757b9ca899d24403885c3dd1bf`,
     fetch Mathlib's cache, and build `OAI.NumberTheory.BSD.WeakBSD` under
     Lean `v4.34.1` on a Linux host with `vm.max_map_count >= 262144` (or
     build Lean with `-DMMAP=OFF`).
  2. Export `LEAN_PATH="<build_dir>:$(lake env printenv LEAN_PATH)"` from
     `openai/math/lean`.
  3. Compile the 69 local modules in `verification/plan.json` (excluding
     `OAI.*` and the standalone duplicate `Martin21`), followed by
     `KhawwamIntegrated.lean`, `KhawwamBSD.lean`, and `FinalIntegrationAudit.lean`
     using `lean -R . -o <build_dir>/<Mod>.olean <Mod>.lean`.

## Contents and historical archive note

- **Paper:** [`paper/paper.pdf`](paper/paper.pdf) (compiled from [`paper/paper.tex`](paper/paper.tex) and [`paper/references.bib`](paper/references.bib); Hexagon preprint [`hexagon:2612.05289`](https://hexagonmath.org/abs/2612.05289)).
- **Palomar Registry companion repo (Lean `v4.37.1`, 8 theorems verified by Comparator, `con-ron`, and `nanoda`):** <https://github.com/jacobalansussman/al-khawwam-palomar> (Palomar verification passed, submission `2iqy4wpdj02x`).
- **Prove2Me verified formalization (Lean `v4.33.1`, 2 definitions + 10 proved public theorems):**
  - Problem 26 (`AlKhawwam.run26_correct`): <https://prove2.me/theorems/71345c99-bed4-52e2-b259-5df20aea5db1>
  - Problem 27 (`AlKhawwam.run27_correct`): <https://prove2.me/theorems/76c5c7a5-7ac2-5d07-a1f5-59959a1e4e5b>
  - Analytic Mellin split (`AlKhawwam.split_of_ray`): <https://prove2.me/theorems/7e5ecbfb-78e6-5ccc-87f4-9bc97ca7338d>
- Root `.lean` files, `OldestOpen/`, and the selected `OAI/` statement files
  match `SOURCE_SHA256SUMS` byte for byte.
- `verification/plan.json`, `verification/results.json`, and
  `verification/archive-hashes.json` preserve the earlier 221-module conditional
  verification archive (151 upstream OAI modules + 70 local modules, prior to
  building the full upstream BSD closure).
- `verification/source-status.json` records current per-module statuses
  (`KhawwamIntegrated`, `KhawwamBSD`, and `FinalIntegrationAudit` verified
  `EXIT 0`; `FinalIntegrationSmoke` not run end to end).
- Of the 81 local `.lean` files, 72 were compiled in the exact-source run
  above. The other nine are not part of that build and nothing in it imports
  them: `Martin21.lean` (standalone duplicate, see below),
  `IndependentConductorAudit.lean` (checked separately),
  `FinalIntegrationSmoke.lean` (not run end to end), and six side files with
  no recorded compile: `GlobalCoefficientAssembly.lean`, `GoodPrimeFactors.lean`,
  `KhawwamHootCheck.lean`, `KhawwamSmoke.lean`, `KhawwamUpstream.lean`, and
  `LocalCoefficientRecurrence.lean`.
- `verification/integration-results.json` is the record of the first
  integration run earlier on 2026-12-20, kept as it was written. In that run
  the three final modules were compiled from module-mode copies,
  `FinalIntegrationFixtures.lean` (since removed) still existed, and
  `FinalIntegrationSmoke` stopped at `vm.max_map_count = 65530`. It is
  superseded by `verification/final-integration-receipt.json`.
- Most files in `verification/logs/` (176 of 228) are 0 bytes, which is normal
  for silent successful Lean compilations with no `#check` or `#print` output;
  see `verification/results.json` for every recorded exit code.
- `integration/` preserves the sanitized source lock, dependency route, and
  historical pre-integration preflight snapshot.
- `Martin21.lean` duplicates declarations from the modular `KhawwamMartin*`
  files and should only be checked in its own separate invocation.

## Licensing and vendored upstream files

- **Our files:** Licensed under the Apache License, Version 2.0 ([`LICENSE`](LICENSE)).
- **Vendored upstream files:** The 151 files under `OAI/` (listed with SHA-256
  hashes in `verification/OAI-bridge.sha256`) are unmodified copies from
  `openai/math`, byte-identical to the files at commit
  `82134501e62799757b9ca899d24403885c3dd1bf`, under the Apache License, Version
  2.0 ([`LICENSE-openai-math.txt`](LICENSE-openai-math.txt)).
- **Files modified from upstream:** `KhawwamLiteIntegral.lean`,
  `KhawwamLiteModel.lean`, and `KhawwamLiteRedPair.lean` are adapted from
  `openai/math` files at commit `25d68c071b4859f800ddbe07a3d51f37830104d2`.
  Each says so in its header and names the file it came from; the upstream
  license applies to the parts taken from there.
