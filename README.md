# Lean formalization of local stochastic volatility models

Lean 4 proofs of weak existence and exact calibration for local stochastic
volatility models, together with reusable results in stochastic analysis,
weak differentiation, entropy estimates and nonlinear Fokker–Planck equations.

**Current milestone: the real-valued factor G0 branch is assembled from the
original coefficient assumptions to the calibrated weak SDE.** Other branches
of the companion book are not yet formalized end to end.

## Main theorem

[`original_calibrated_weak_existence_point`](LSV/Classical/OriginalCalibratedWeakExistence.lean)
constructs a continuous weak solution from the original coefficient data,
their required weak spatial derivatives and a deterministic initial state.
The normalized variance can depend on time, price and factor.
The conclusions include:

- the original conditional-expectation quotient in the SDE;
- calibration to the scalar target diffusion at every time;
- occupation densities and positive-time Sobolev regularity for their roots;
- two Brownian drivers with the prescribed correlation;
- the true martingale property of the exponential price.

The theorem does not assume a solution, a convergent approximation, a path law,
or Brownian drivers as input. The general initial-law variant retains its
explicit integrability budgets. See the [current scope](STATUS.md) and the
[statement-level G0 audit](FINAL_G0_AUDIT.md) for the exact boundaries.

This milestone does **not** assert uniqueness or strong existence for the
coupled LSV system. Heston/positive factors, E2, singular variance, finite growth
budgets, denominator regularization and numerical error results are not all
formalized end to end. Scalar strong existence and uniqueness concern the
scalar target equation.

## Reusable results

The [catalogue](FORMALIZED_RESULTS_CATALOG.md) describes **55 families** beyond
the main LSV existence theorem, with hypotheses, limitations and source links.
Its **71 representative statements** have individual kernel axiom checks.
They include Lévy's Brownian characterization, Itô isometry, martingale
estimates and localization, path-space tightness, scalar diffusion theory,
weak Sobolev calculus, BV entropy comparison, weighted products and conditional
flux convergence.

The [declaration index](FORMALIZED_DECLARATIONS.csv) contains 6,098 textual
`theorem`/`lemma` entries from the inventory snapshot. It includes technical
and private declarations; this is not a count of independent or novel results.

## Build and verify

Install Git, Python 3 and Lean's `elan` toolchain manager. From a fresh clone:

```sh
./scripts/bootstrap.sh
lake exe cache get
./scripts/verify.sh
```

Lean is pinned by `lean-toolchain`; the exact Mathlib commit is in
`MATHLIB_REV`. Bootstrap prepares the local `mathlib/` path dependency.
The first setup requires network access, a dependency cache and sufficient
disk space. Build products, toolchains and dependency checkouts are not included.

For a build without the extended signature checks:

```sh
lake build LSV LSV.OriginalCalibratedWeakExistenceAudit LSV.FormalizedResultsInventoryAudit
```

Verification compiles the project, checks registered signatures and reports
kernel axiom dependencies. The checked statements use only the standard Lean
axioms `propext`, `Classical.choice` and `Quot.sound`. Scope and hypotheses
still matter: compilation alone does not identify a formal statement with every
claim in the companion book.

## Navigation

| Location | Contents |
| --- | --- |
| [LSV/](LSV/) | Definitions and proofs; module paths are kept stable. |
| [LSV/Classical/](LSV/Classical/) | Constructions from the original coefficient data. |
| [docs/](docs/README.md) | Reading routes and documentation index. |
| [STATUS.md](STATUS.md) | Current verified scope and remaining branches. |
| [FORMALIZED_RESULTS_CATALOG.md](FORMALIZED_RESULTS_CATALOG.md) | Mathematical statements in LaTeX, hypotheses and precise limitations. |
| [verification/](verification/README.md) | Current verification records and archived checkpoints. |
| [docs/history/](docs/history/README.md) | Historical working notes and audit reports. |
| [scripts/](scripts/) | Reproducible dependency setup and verification. |

## Citation and licence

Author: **Romain Dufetelle**. Use [CITATION.cff](CITATION.cff) to cite this
repository. The [companion book](https://doi.org/10.5281/zenodo.23647895) and
[research manuscript](https://doi.org/10.5281/zenodo.23594980) have separate
Zenodo identifiers; neither DOI identifies a software release of this repository.

Original project material is licensed under **CC BY 4.0**, with attribution
to Romain Dufetelle. See [LICENSE](LICENSE) and [LICENSE-NOTICE.md](LICENSE-NOTICE.md).
Third-party components retain their own licences. In particular, the fixed-point
proofs by **harfe** retain their MIT licence and
[provenance](third_party/fixed-point-theorems/PROVENANCE.md).

Reports of incorrect hypotheses, missing dependencies, circular arguments or
mismatches with the mathematical statements are welcome.
