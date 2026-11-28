> Historical working record. For the current scope, see [STATUS.md](../../STATUS.md).

# Gaussian inverse-factor bridge — 27 October 2026

`LSV/GaussianInverseFactorBudget.lean` proves two statements for an arbitrary
sequence of densities on possibly different domains, represented through a
common measure by zero extension. Suppose the inverse factor diffusion weight
`w_n` obeys `0 ≤ w_n ≤ C exp(β y²)` and the densities have a common bound
`∫ p_n exp(γ y²) ≤ G`, with `β < γ`. Then Lean proves

    ∫ p_n w_n ≤ C G

and, for every `R ≥ 0`,

    ∫_{|y|>R} p_n w_n ≤ C G exp(-(γ-β)R²).

The integrability of `p_n w_n` is *derived*, not assumed. Set
`w_n = η_n⁻²` for the inverse-factor moment `Q_n` of the LSV entropy proof.
Only measurability, positivity, the original subquadratic growth bound, and
a Gaussian factor moment are used. The gap between β and γ is available under
the book's G₀ assumption for every fixed Gaussian exponent γ.

`TorusLSVData.inverseFactorMoment_le_of_gaussian` identifies this bound with
the existing smooth LSV cell's `inverseFactorMoment`. The theorem
`growing_tori_entropy_threshold_of_gaussian` then supplies **one constant**
`Q = C G + 1` for an arbitrary family of smooth tori and proves the book's
threshold inequality on every cell:

    log 2 ≤ E_n  ⇒  exp(2 E_n) ≤ 4 Q D_n.

The theorem remains a **bridge**: this commit does not prove the uniform
Gaussian estimate for the *actual growing-torus factor marginals*, nor
instantiate the growing-domain approximation family in the generic sequence.
It therefore does not yet establish the whole-space LSV theorem. The
previous fixed-torus entropy/BV result is unchanged.
