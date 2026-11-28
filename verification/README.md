# Verification records

`current/` contains the checks for the 28 November 2026 publication snapshot:

- `build.log`: compilation of the project and the two milestone audit modules;
- `signatures.log`: registered signature checks from `Inspect.lean`;
- `axioms.log`: registered axiom checks from `Verify.lean`;
- `vendor.log`: preserved third-party fixed-point axiom checks;
- `inventory.log`: the selected reusable-result axiom checks;
- `summary.json`: scope, command results and axiom counts;
- `SHA256SUMS`: hashes of the published Lean sources and dependency pins.

`history/2026-11-04/` preserves the previous public checkpoint. Other historical
reports are in [docs/history](../docs/history/README.md). These records concern
their own snapshots; they do not certify all branches of the companion book.

Run `./scripts/verify.sh` to reproduce the checks. A new run writes into
`verification/local/`, which is ignored by Git. Compilation and logical axiom
checks do not replace an examination of the statements and their hypotheses.
