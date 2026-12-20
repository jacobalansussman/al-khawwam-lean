# Al-Khawwām Lean work

This repository preserves the Lean 4 (`v4.34.1`) formalization and verification
evidence for Al-Khawwām problems 26 and 27: positive rational solutions of
`x^3 + y^2 = n` and `x^3 + y^3 = n`.

## Completed ordinary Lean 4.34.1 integration (2026-12-20)

The full upstream dependency closure in [openai/math at
`82134501e62799757b9ca899d24403885c3dd1bf`](https://github.com/openai/math/commit/82134501e62799757b9ca899d24403885c3dd1bf)
— `OAI.NumberTheory.RankCircuits.LT.Coda`, `OAI.NumberTheory.BSD.RADCOM`, and
`OAI.NumberTheory.BSD.WeakBSD` (`23,636` Lake build jobs) — was compiled under
pinned Lean `v4.34.1` (`5045d0056413266e57c625dcd7c365b10e377c52`) and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

Using Lean 4.34.1's `module` mode (adding `module` / `public import` /
`@[expose] public section` headers without altering any definition, theorem
statement, or proof body, so Lean loads public `.olean` interfaces rather than
mmap'ing 23,600+ `.olean.private` files past Linux's default `vm.max_map_count
= 65530`), all 69 local modules plus `KhawwamIntegrated`, `KhawwamBSD`,
`FinalIntegrationAudit`, and `FinalIntegrationFixtures` compiled cleanly with
exit code `0`:

- `OldestOpen.Khawwam.Abel.answer26_correct (n : ℚ) (hn : 0 < n) : answer26 n hn = true ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 2 = n`
- `OldestOpen.Khawwam.Abel.answer27_correct (n : ℚ) (hn : 0 < n) : answer27 n hn = true ↔ ∃ x y, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 = n`
- `OldestOpen.Khawwam.Abel.smoke_answer26_3_8 : answer26 (3 / 8) _ = true`
- `OldestOpen.Khawwam.Abel.smoke_answer27_1_4 : answer27 (1 / 4) _ = true`
- Audited axioms for `WeierstrassCurve.Affine.Rat.weakBSD`,
  `OAI.NumberTheory.BSD.RADCOM.main`, `OAI.NumberTheory.RankCircuits.LT.modularity`,
  `OldestOpen.Khawwam.Abel.atlas_input`, `answer26_correct`, and
  `answer27_correct`: **`[propext, Classical.choice, Quot.sound]` only** (zero
  `sorry`, zero custom axioms). See
  [`verification/final-integration-receipt.json`](verification/final-integration-receipt.json)
  and the logs in `verification/logs/` (`KhawwamIntegrated.log`,
  `KhawwamBSD.log`, `FinalIntegrationAudit.log`, `FinalIntegrationFixtures.log`,
  `OAI_WeakBSD_Audit.log`).

**Remaining host-level gates (honest scope):**
- This is an **ordinary Lean 4.34.1** build and axiom audit, not the separate
  Landlock/systemd official Comparator run (the Colab runner kernel returns
  `ENOSYS` for Landlock).
- Interpreter `#eval` in `FinalIntegrationSmoke.lean` still hits Linux's
  `vm.max_map_count = 65530` when loading transitive OAI `.ir` files; generated
  C for `KhawwamBSD` confirms `OAI.NumberTheory.BSD.RADCOM.main` is completely
  erased at runtime, and kernel-checked fixture theorems pass in
  `FinalIntegrationFixtures.lean`.

## Prior conditional record (221-module archive)

The independent verification archive records 221 successful module compilations:
151 upstream OAI modules and 70 package/local modules, including the combined
`Martin21.lean`. A separate `IndependentConductorAudit.lean` also compiled.
The source hashes for all 221 modules were matched to the recorded successful
results when preparing this repository. No Lean build was run for publication.

The checked portions include the conductor bounds, the restricted rational
minimal-level Atlas trace statement, local matching for nonzero integral
Mordell parameters, and the conditional `via26_correct` / `via27_correct`
endpoints. The audit records only `propext`, `Classical.choice`, and `Quot.sound`
for the audited declarations. This does not discharge explicit hypotheses.
The trace statement is a specialization, not the unrestricted general Martin theorem.

Both conditional endpoints still require:

- `[OAI.NumberTheory.RankCircuits.XL.Sys.Euler]`;
- `OAI.NumberTheory.BSD.MainStatement`;
- `OldestOpen.Khawwam.Abel.AtlasInput`;
- a positive rational input.

`AtlasInput` requires a matching pervasive, strong Atlas for every nonzero
integral Mordell parameter. Full signatures and assumptions are preserved in
[the independent audit](verification/logs/IndependentConductorAudit.log).

## Pending integration

`KhawwamIntegrated.lean` and `KhawwamBSD.lean` were attempted but did not
compile in the recorded run: required `LT.Coda` / downstream imports were
unavailable. Their proof bodies are not established by that failed attempt.
Further source or interface errors have not been excluded.

`FinalIntegrationAudit.lean` and `FinalIntegrationSmoke.lean` are prepared,
unexecuted checks. The latter uses the actual `answer26` and `answer27`
entry points with positive fixtures `3/8` and `1/4`. There is no successful
end-to-end final-solver execution in this record. Earlier dependency-level
regression output does not establish it.

The preserved preflight is a historical snapshot reporting 10,927 missing
upstream artifacts. It is not a live build-status report. The source lock
contains the exact upstream/local hashes and dependency order prepared for
integration. Machine-specific roots were removed. No integration runner is
included, and this repository does not manage any external build process.

## Contents and evidence

- Root Lean files, `OldestOpen/`, and the selected `OAI/` dependencies are
  unchanged source bytes from the independent verification archive.
- `verification/results.json` and `plan.json` identify the 221 successful
  modules, their source hashes, exit codes, and recorded order.
- `verification/source-status.json` distinguishes those modules, the separate
  audit, supplementary sources, and pending integration checks. Not every
  included source is covered by the 221-module success record.
- `verification/logs/` contains the independent logs with machine-specific
  paths redacted; compiler diagnostics and theorem signatures are retained.
- `integration/` contains the sanitized source lock, dependency route, and
  historical pending preflight.
- `verification/archive-hashes.json` records the three local input archives.
  Their internal checksum manifests were verified before staging.
- `SOURCE_SHA256SUMS` covers the Lean sources included here.

Archive scripts, private operational receipts, cached build trees, compiled
objects, and unrelated documents are excluded. The included Apache license
is the supplied upstream license; it is retained for upstream source attribution.

## Exact dependency references

- Lean: `leanprover/lean4:v4.34.1`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`, pinned in the
  supplied Lake configuration and manifest.
- Integration upstream: [openai/math at
  82134501e62799757b9ca899d24403885c3dd1bf](https://github.com/openai/math/commit/82134501e62799757b9ca899d24403885c3dd1bf).
- Original package upstream reference: `25d68c071b4859f800ddbe07a3d51f37830104d2`
  in the same repository. The independent receipt reports that all 151 selected
  upstream dependency hashes match both revisions. The selected source hashes
  are preserved in `verification/OAI-bridge.sha256`.

## Reproduction limits

Use an isolated environment with the exact Lean and Mathlib pins. The source
snapshot is not a complete upstream checkout. The supplied small-project
Lake configuration is retained unchanged; a blanket `lake build` is not a
claim that all targets will build.

For the recorded conditional check, compile the modules in
`verification/plan.json` sequentially, with this source root and the pinned
Mathlib on Lean's search path, writing outputs to an isolated build directory.
Then compile `IndependentConductorAudit.lean` and inspect its signatures and
axiom lists. `Martin21.lean` duplicates declarations from the modular version;
check it in its own Lean invocation, not by importing both versions together.

Final integration additionally needs the full pinned upstream dependency
closure. Only after those dependencies and the local modules are available
should `KhawwamIntegrated.lean`, `KhawwamBSD.lean`,
`FinalIntegrationAudit.lean`, and `FinalIntegrationSmoke.lean` be checked.
A timeout or missing dependency is inconclusive. Successful final checks must
be recorded before changing the pending status above.
