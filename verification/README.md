# Verification records

`current/` contains the build, signature and axiom logs for the initial public
snapshot (4 November 2026). The corresponding source hashes and scope are in
`../KILLED_DYNKIN_COMPARISON_AUDIT.json`.

The other audit JSON files at the repository root are historical checkpoints.
They validate their recorded intermediate statements, not completion of the
entire LSV theorem. Historical working notes may refer to older logs which
are not included in this public snapshot.

To rerun the checks, use `./scripts/verify.sh`.
