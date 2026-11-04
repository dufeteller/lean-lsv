# Vendored finite-dimensional fixed-point proofs

Source: https://github.com/harfe/fixed-point-theorems-lean4
Upstream commit: 93a3eed3364281a9dbf9652bb52356a8db65057c
License: MIT; see LICENSE in this directory. Copyright (c) 2026 harfe.

Only the five source modules needed for Brouwer were copied. No upstream
build scripts were executed. The project retains its own Lean 4.34.0 toolchain
and pinned Mathlib; local compatibility edits, if required, are listed below.
The imported proof is not an analytic axiom. Its complete dependency closure
must pass the same Lean-kernel axiom audit as the LSV theorems before use.

## Local compatibility edits

None. All five copied Lean files are byte-for-byte identical to the pinned
upstream commit. They compiled successfully with Lean 4.34.0 and the project
Mathlib commit. Kernel audits of Brouwer, its unit-cube theorem and the actual
LSV finite-step theorems report only propext, Classical.choice and Quot.sound.
See verification/vendor-brouwer-axioms.txt and the full stage-16 build/audit.
