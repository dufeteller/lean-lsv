# Lean formalization of local stochastic volatility models

A work-in-progress Lean 4 formalization of weak existence and exact calibration
for local stochastic volatility (LSV) models, with reusable results in stochastic
analysis, measure theory and nonlinear Fokker–Planck equations.

**The complete global LSV existence theorem has not yet been formalized.**
The repository distinguishes proved intermediate results from construction and
assembly steps that remain open.

## Current scope

Points **1–13 of the reference programme are completed for the real-valued
factor branch G0**, under its stated coefficient and initial-law assumptions.
They include:

- Scalar diffusion construction, strong existence, pathwise uniqueness,
  stability, positive densities and Gaussian kernel bounds.
- Concrete coefficient and initial-law approximations, finite Fourier systems,
  periodic weak solutions and conditional entropy.
- Uniform moments, entropy, dissipation and Sobolev estimates.
- Whole-space compactness, identification of the nonlinear fluxes, and a global
  Fokker–Planck solution with its initial trace and calibrated marginals.

Regularized, localized SDEs are also constructed on continuous-path spaces,
with their Brownian drivers, generator martingales and stopped Dynkin
identities. These are intermediate models; they do not yet establish the
original global coupled LSV SDE.

**Points 14 and 15 remain open.** The immediate obstacle is proving that the
sum of the actual interior adjoint Euler residuals converges to zero in L1.
Subsequent work must remove localization and regularization, assemble the
original stochastic model, and instantiate the unified theorem for Heston,
E2 and singular-variance branches without strengthening their assumptions.

See [the current status](STATUS.md) and
[the detailed reference programme](WHOLE_SPACE_COMPLETION_STATUS.md).
The latter includes historical checkpoints in French.

## Selected entry points

- `scalarEuler_exists_positive_gaussian_density`
- `original_periodic_calibrated_law_with_entropy`
- `original_whole_space_regular_fokker_planck`
- `original_localized_sde_approximations`
- `original_localized_killed_approximations`

The Lean statements specify the exact hypotheses and conclusions. Scalar
uniqueness and strong existence are not claims about the original coupled
LSV model. A generic result with an intermediate premise is not a completed
application until that premise has been proved for the actual construction.

## Build and verification

Install Lean's `elan` toolchain manager, then run from the repository root:

```sh
./scripts/bootstrap.sh
lake exe cache get
lake build LSV
lake env lean Inspect.lean
lake env lean Verify.lean
```

The Lean version is pinned in `lean-toolchain`. Mathlib is a local path
dependency at `mathlib`; the bootstrap script prepares the revision recorded
in `MATHLIB_REV`. Other dependencies are recorded in `lake-manifest.json`.
The initial setup requires network access and sufficient disk space for the
Lean toolchain and dependency cache.

`Inspect.lean` checks registered declarations and interfaces. `Verify.lean`
reports their axiom dependencies. Recorded audits use only the standard Lean
axioms `propext`, `Classical.choice` and `Quot.sound`, with no admitted proofs
or additional mathematical axioms. Audit reports describe the snapshots and
statements they checked.

Compilation checks the formal statements. It does not by itself establish
that every intended theorem has been formalized or that every intermediate
premise has been discharged.

## Repository layout

- `LSV/`: formal definitions and proofs.
- `LSV/Classical/`: constructions connected to the original coefficient data.
- `FixedPointTheorems/`: vendored fixed-point proofs.
- `Inspect.lean` and `Verify.lean`: signature and axiom checks.
- `*_STATUS.md` and `*_AUDIT.json`: scope, checkpoints and audit reports.

## Citation and attribution

Author: **Romain Dufetelle**. Citation metadata is provided in
[CITATION.cff](CITATION.cff).
The companion book is available at
[Zenodo, DOI 10.5281/zenodo.23647895](https://doi.org/10.5281/zenodo.23647895).
That DOI identifies the book, not this code repository.

Original project material is licensed under **CC BY 4.0**; see [LICENSE](LICENSE).
Attribution to Romain Dufetelle is required under that licence.
Third-party material retains its own licence and attribution. In particular,
the vendored fixed-point proofs by **harfe** retain their MIT licence; see
[their provenance](third_party/fixed-point-theorems/PROVENANCE.md) and
[preserved licence](third_party/fixed-point-theorems/LICENSE).
External dependencies retain their respective licences.

Reports of incorrect hypotheses, missing dependencies, circular arguments or
mismatches with the mathematical statements are welcome.
