# Catalogue of formalized results beyond the LSV existence theorem

Documentation updated on 28 November 2026.

This catalogue groups **55 families** of mathematical results, represented by
**71 Lean statements** with individual kernel axiom checks. The main assembled
G0 LSV existence theorem is described in [STATUS.md](STATUS.md) and
[FINAL_G0_AUDIT.md](FINAL_G0_AUDIT.md).

Each entry gives a mathematical statement, a displayed LaTeX formula, its scope
and limitations, and links to the exact Lean declarations. The formulas are
readable presentations of the formal results: namespace parameters, typeclass
instances and the concrete construction predicates remain specified by the
linked Lean statements. An implication with explicit premises does not assert
that its inputs exist in every model.

## Conventions

- All a.e. assertions and integrals use the measure named in the entry; unlabelled
  spatial integrals use Lebesgue measure. Measurability and integrability stated
  in an entry are part of its premises.
- $D_vu=U$ weakly means $int Uphi=-int uD_vphi$ for smooth compactly supported
  tests. Root-gradient formulas are assigned the value zero on the density's
  zero set, as justified by the corresponding theorem.
- $mathcal P(E)$ denotes probability measures with the narrow topology.
  A process identity simultaneous in time a.s. is stronger than an a.s. identity
  proved separately at each time; the wording below follows the formal theorem.
- The [CSV index](FORMALIZED_DECLARATIONS.csv) records **6,098 textual theorem/lemma
  entries** from 1,619 modules and 159,923 source lines at the inventory snapshot.
  It includes technical and private declarations, not independent research results.
  The subsequent inventory audit module is not included in that historical count.

## Contents

- Analysis and weak differentiation
- Time, BV and compactness
- Conditioning and fluxes
- Scalar diffusions and PDEs
- LSV constructions and entropy
- Probability and stochastic calculus

## Analysis and weak differentiation

### 1. Unbounded weighted products

**Mathematical statement.** Let $p_n,p\in L^1(\mu)$, with $p_n\ge0$, $p_n\to p$ almost everywhere and in $L^1$. Let $h_n,h$ be a.e. strongly measurable, with $h_n\to h$ a.e. Suppose, for some $s>1$, that $|h_n|^sp_n$ is integrable and its integral is uniformly bounded. Then $hp$ is integrable and the weighted products converge strongly:

$$
\sup_n\int |h_n|^s p_n\,d\mu<\infty
\quad\Longrightarrow\quad
\|h_np_n-hp\|_{L^1(\mu)}\longrightarrow0.
$$

**Scope:** general.

**Limitations.** The weighted moment assumption is essential to this statement; convergence of the densities alone is insufficient.

**Lean declarations:**

- `LSV.weighted_products_L1` — [LSV/WeightedProducts.lean:126](LSV/WeightedProducts.lean#L126).

### 2. Entropy convergence by Vitali

**Mathematical statement.** On a finite measure space, let $p_n\ge0$ be a.e. strongly measurable, converging a.e. to $p$, with a uniform integrable $L^m$ budget for some $m>1$. Then $p\log p$ is integrable and the entropies converge in $L^1$, with $0\log0=0$. The companion growth criterion proves uniform integrability of $\Phi(p_n)$ whenever $\Phi$ is continuous, $W(p_n)\ge0$ has uniformly bounded integrals, and for every $\varepsilon>0$ one has $|\Phi(x)|\le\varepsilon W(x)+K_\varepsilon$ on $x\ge0$.

$$
\sup_n\int p_n^m\,d\mu<\infty,qquad p_n\to p\ \text{a.e.}
\quad\Longrightarrow\quad
\|p_n\log p_n-p\log p\|_{L^1(\mu)}\to0.
$$

**Scope:** general.

**Limitations.** A proved specialization of classical Vitali arguments, rather than a new universal Vitali theorem.

**Lean declarations:**

- `LSV.entropy_vitali_Lp` — [LSV/EntropyVitali.lean:182](LSV/EntropyVitali.lean#L182).
- `LSV.growth_uniformIntegrable` — [LSV/EntropyVitali.lean:62](LSV/EntropyVitali.lean#L62).

### 3. Entropy convergence on an infinite measure space

**Mathematical statement.** Let $p_n,p\in L^1(\mu)$, with $p_n\ge0$ and $p_n\to p$ a.e. Let $W\ge1$ be measurable, with finite-measure sublevel sets and $e^{-W-1}\in L^1(\mu)$. If $m>1$ and the following two budgets are finite, then the entropy convergence is global:

$$
\sup_n\int p_n^m\,d\mu<\infty,qquad
\sup_n\int W^2p_n\,d\mu<\infty
\quad\Longrightarrow\quad
\|p_n\log p_n-p\log p\|_1\to0.
$$

**Scope:** general.

**Limitations.** The confinement assumptions control entropy tails; tightness alone does not imply this conclusion.

**Lean declarations:**

- `LSV.global_entropy_L1` — [LSV/GlobalEntropyConvergence.lean:15](LSV/GlobalEntropyConvergence.lean#L15).

### 4. Strong convergence of all density roots

**Mathematical statement.** For nonnegative integrable $p_n,p$, strong $L^1$ convergence gives strong convergence of every root along the same sequence. The roots belong to the indicated $L^r$ spaces; no new extraction is needed for different exponents.

$$
\|p_n-p\|_1\to0
\quad\Longrightarrow\quad
\forall r\ge1,\qquad
\int |p_n^{1/r}-p^{1/r}|^r\,d\mu\to0.
$$

**Scope:** general.

**Limitations.** No gradient convergence follows without an additional gradient or dissipation budget.

**Lean declarations:**

- `LSV.density_root_strong_convergence` — [LSV/DensityRootStrongConvergence.lean:48](LSV/DensityRootStrongConvergence.lean#L48).
- `LSV.same_density_all_root_limits` — [LSV/DensityRootStrongConvergence.lean:75](LSV/DensityRootStrongConvergence.lean#L75).

### 5. Weak chain rule for density roots

**Mathematical statement.** On $\mathbb R^2$, let $p,D\in L^1$, $p\ge0$, and $D_vp=D$ weakly in a fixed direction $v$. For $1<r<2$, set $G=r^{-1}p^{1/r-1}D$ on $\{p>0\}$ and $G=0$ on $\{p=0\}$. If $|G|^r$ is integrable, then $p^{1/r},G\in L^r$ and $D_v(p^{1/r})=G$ weakly. The weighted version obtains the required integrability from a positive weight $w$:

$$
\int \frac{wD^2}{p}<\infty,\qquad
\int p\,w^{-r/(2-r)}<\infty
\quad\Longrightarrow\quad
D_v(p^{1/r})=\frac1r p^{1/r-1}D\in L^r.
$$

**Scope:** general in dimension two.

**Limitations.** The formula uses the zero-set convention above. The implemented result is directional and two-dimensional.

**Lean declarations:**

- `LSV.weak_density_root_chain_closed` — [LSV/ClosedWeakRootChain.lean:37](LSV/ClosedWeakRootChain.lean#L37).
- `LSV.weighted_dissipation_root_chain` — [LSV/ClosedWeakRootChain.lean:65](LSV/ClosedWeakRootChain.lean#L65).

### 6. Weak derivatives vanish on the zero set

**Mathematical statement.** Let $p,D\in L^1(\mathbb R^2)$, with $p\ge0$ a.e. and $D_vp=D$ in distributions for a fixed direction $v$. Then the weak derivative vanishes a.e. wherever $p$ vanishes:

$$
D=0\qquad\text{a.e. on }\{p=0\}.
$$

**Scope:** general in dimension two.

**Limitations.** This property is derived and then used to close the root chain rule; it is not supplied as an extra zero-set hypothesis.

**Lean declarations:**

- `LSV.weak_nonnegative_derivative_zero_set` — [LSV/WeakDensityZeroSet.lean:52](LSV/WeakDensityZeroSet.lean#L52).

### 7. An integrable weak product rule

**Mathematical statement.** Let $u,U,b,B\in L^1(\mathbb R^2)$, with $D_vu=U$ and $D_vb=B$ weakly. Assume in addition that $ub$, $uB$ and $Ub$ are integrable. Then:

$$
D_v(ub)=Ub+uB\qquad\text{in distributions}.
$$

**Scope:** general in dimension two.

**Limitations.** The cross-product assumptions must be retained: the statement does not assert closure of arbitrary products in W^{1,1}.

**Lean declarations:**

- `LSV.weak_product_integrable` — [LSV/WeakProductRule.lean:86](LSV/WeakProductRule.lean#L86).

### 8. Regularized inverses and weak quotients

**Mathematical statement.** Let $p,D,u,U\in L^1(\mathbb R^2)$, $p\ge0$, $D_vp=D$ and $D_vu=U$ weakly, and let $c>0$. The shifted inverse $(p+c)^{-1}-c^{-1}$ is integrable and has the expected weak derivative. If also $uD\in L^1$, the quotient rule holds:

$$
D_v\!\left(\frac1{p+c}-\frac1c\right)
=-\frac{D}{(p+c)^2},\qquad
D_v\!\left(\frac{u}{p+c}\right)
=\frac{U}{p+c}-\frac{uD}{(p+c)^2}.
$$

**Scope:** general in dimension two.

**Limitations.** The positive constant c is retained. Only locally positive denominators require the separate localization modules.

**Lean declarations:**

- `LSV.weak_shifted_inverse` — [LSV/WeakInverseQuotient.lean:59](LSV/WeakInverseQuotient.lean#L59).
- `LSV.weak_quotient_positive_background` — [LSV/WeakInverseQuotient.lean:140](LSV/WeakInverseQuotient.lean#L140).

### 9. Weak differentiation of a marginal

**Mathematical statement.** For $F,D\in L^1(\mathbb R^2)$ satisfying $\partial_xF=D$ weakly, integration in the second coordinate commutes with the weak derivative. Equivalently, for every $\beta\in C_c^\infty(\mathbb R)$:

$$
\int_{\mathbb R}\!\left(\int_{\mathbb R}D(x,y)\,dy\right)\beta(x)\,dx
=-\int_{\mathbb R}\!\left(\int_{\mathbb R}F(x,y)\,dy\right)\beta'(x)\,dx.
$$

**Scope:** general in dimension two.

**Limitations.** The conclusion is distributional; no pointwise classical differentiation is assumed.

**Lean declarations:**

- `LSV.weak_marginal_derivative` — [LSV/WeakMarginalDerivative.lean:56](LSV/WeakMarginalDerivative.lean#L56).

### 10. Mollification and weak differentiation

**Mathematical statement.** Let $p\in L^1(\mathbb R^2)$ and let $D$ satisfy the module's distributional identity $D_vp=D$ against all smooth compact tests. For the concrete smooth compact mollifiers $\varphi_n$ used in the project:

$$
D_v(p*\varphi_n)(z)=(D*\varphi_n)(z)
\qquad(n\in\mathbb N,\ z\in\mathbb R^2).
$$

**Scope:** general in dimension two.

**Limitations.** The exact theorem uses lsvMollify and its fixed test-function infrastructure; extracting a general Mathlib interface would be separate work.

**Lean declarations:**

- `LSV.weak_derivative_mollify` — [LSV/WeakMollification.lean:56](LSV/WeakMollification.lean#L56).

### 11. Variational identification of quadratic dissipation

**Mathematical statement.** Let $S$ be a linear subspace of a real Hilbert space $H$ and let $\ell:S\to\mathbb R$ be linear. If the quadratic supremum below is finite, there is a minimum-norm representer $g\in H$. A uniform bound by $B$ on the quadratic expression yields $\|g\|^2\le B$.

$$
Q=\sup_{u\in S}\{2\ell(u)-\|u\|^2\}<\infty
\quad\Longrightarrow\quad
\langle g,u\rangle=\ell(u),\qquad \|g\|^2=Q,
\qquad
\|g\|\le\|h\|\ \text{for every other representer }h.
$$

**Scope:** general.

**Limitations.** Completeness of H is required; density of S is not. This is a formal Hilbert representation argument used for weak gradients.

**Lean declarations:**

- `LSV.weak_dissipation_identification` — [LSV/WeakDissipation.lean:68](LSV/WeakDissipation.lean#L68).
- `LSV.quadratic_bound_representation` — [LSV/WeakDissipation.lean:41](LSV/WeakDissipation.lean#L41).

### 12. Representing Lp functionals on a finite-measure exhaustion

**Mathematical statement.** Let $A_n\uparrow\Omega$ be measurable sets of finite measure and let $r,s>1$ be conjugate exponents. Every continuous linear functional $\Lambda:L^s(\mu)\to\mathbb R$ has a measurable representing density $G\in L^r(\mu)$ with the norm bound below. The represented tests in this theorem are measurable, bounded functions supported in some $A_n$.

$$
\int |G|^r\,d\mu\le\|\Lambda\|^r,\qquad
\Lambda(f)=\int Gf\,d\mu
\quad\text{for bounded measurable }f,\
\operatorname{supp}f\subset A_n\text{ for some }n.
$$

**Scope:** general.

**Limitations.** The statement does not package the full abstract isometric duality of arbitrary Lp spaces for all tests.

**Lean declarations:**

- `LSV.lpFunctional_exists_power_density_on_cover` — [LSV/LpFunctionalGlobalRepresentation.lean:17](LSV/LpFunctionalGlobalRepresentation.lean#L17).

### 13. A strong L1 Taylor remainder estimate

**Mathematical statement.** Let $f\in C^3(\mathbb R^2)$ with $D^3f\in L^1$, and fix $v\in\mathbb R^2$. The translated second-order remainder is integrable and satisfies:

$$
R_vf(x)=f(x+v)-f(x)-Df(x)[v]-\tfrac12D^2f(x)[v,v],
\qquad
\|R_vf\|_{L^1}\le\frac{\|v\|^3}{2}\,\|D^3f\|_{L^1}.
$$

**Scope:** general in dimension two.

**Limitations.** The constant is not claimed to be optimal. Gaussian-profile applications supply additional envelope estimates.

**Lean declarations:**

- `LSV.planarTaylorTranslationRemainder_L1` — [LSV/PlanarAdjointTaylorL1.lean:33](LSV/PlanarAdjointTaylorL1.lean#L33).

## Time, BV and compactness

### 14. A BV representative of a distributional inequality

**Mathematical statement.** Let $E,D\in L^1_{\mathrm{loc}}((a,b))$ and suppose $-\int E\phi'\le\int D\phi$ for every nonnegative $\phi\in C_c^\infty((a,b))$. There is a right-continuous, locally BV representative $H$ of $E$ such that:

$$
H=E\ \text{a.e.},\qquad
H(t)-H(s)\le\int_s^t D(u)\,du
\quad(a<s\le t<b).
$$

**Scope:** general.

**Limitations.** Local bounded variation on the open interval does not assert finite variation up to a singular endpoint.

**Lean declarations:**

- `LSV.distribution_entropy_global_BV` — [LSV/GlobalDistributionBV.lean:38](LSV/GlobalDistributionBV.lean#L38).

### 15. Entropy entry for BV functions

**Mathematical statement.** Let $a<b$, $c,Q>0$, $H\in BV([a,b])$, $A,f\in L^1([a,b])$ and $f\ge0$ a.e. Assume the integrated energy inequality for every $a\le s\le t\le b$, and the coercivity inequality a.e. Then the terminal entropy has a bound independent of $H(a)$:

$$
\begin{gathered}
H(t)-H(s)+c\int_s^t A\le\int_s^t f,
\qquad e^{2H}\le QA,\\
H(b)\le\int_a^b f(u)\,du
-\frac12\log\!\left(\frac{2c(b-a)}{Q}\right).
\end{gathered}
$$

**Scope:** general.

**Limitations.** Descending jumps and the admissible singular BV part are included; coercivity and the forcing budget remain assumptions.

**Lean declarations:**

- `LSV.entropy_entry_from_energy_BV` — [LSV/BVEntropyEnergyEntry.lean:12](LSV/BVEntropyEnergyEntry.lean#L12).

### 16. Endpoint traces of corrected BV entropies

**Mathematical statement.** An antitone $F$ on $(a,T)$ has one-sided endpoint limits in the extended real line. If $D\in L^1([a,T])$, $H\ge m$ on $(a,T)$ and $H(t)-H(s)\le\int_s^tD$ for all interior $s\le t$, the terminal trace is finite and preserves the inequality:

$$
\exists h_T\in\mathbb R:\quad
\lim_{t\uparrow T}H(t)=h_T,\qquad
h_T-H(s)\le\int_s^T D(u)\,du.
\quad
\lim_{t\downarrow a}F(t),\ \lim_{t\uparrow T}F(t)\in[-\infty,+\infty].
$$

**Scope:** general.

**Limitations.** The initial trace may be infinite. A finite terminal trace uses the lower bound and the endpoint forcing budget.

**Lean declarations:**

- `LSV.entropy_terminal_finite_trace` — [LSV/BVEntropyEndpointTraces.lean:12](LSV/BVEntropyEndpointTraces.lean#L12).
- `LSV.corrected_entropy_extended_traces` — [LSV/BVEntropyEndpointTraces.lean:60](LSV/BVEntropyEndpointTraces.lean#L60).

### 17. Strong compactness of the concrete Fourier densities

**Mathematical statement.** For a selected finite-density sequence $p_n$ associated with the module's smooth periodic scalar curve and smooth factor-time profile, there are a strictly increasing extraction $\sigma$ and an $L^1$ density $p$ on the time-space cylinder such that:

$$
\|p_{\sigma(n)}-p\|_{L^1(\mathbb R\times[0,L_x]\times[0,L_y])}\to0,
\qquad \|p\|_{L^1}=T.
$$

**Scope:** specific to the periodic construction.

**Limitations.** The Fourier time controls, spatial estimates and construction interfaces are part of the input framework. This is not a standalone formalization of the full abstract Simon theorem.

**Lean declarations:**

- `LSV.SelectedFiniteDensitySequence.density_strong_subsequence` — [LSV/ActualDensityStrongCompactness.lean:52](LSV/ActualDensityStrongCompactness.lean#L52).
- `LSV.SmoothPeriodicScalarCurve.exists_actual_density_strong_subsequence` — [LSV/ActualDensityStrongCompactness.lean:81](LSV/ActualDensityStrongCompactness.lean#L81).

### 18. A continuous probability curve from moment functionals

**Mathematical statement.** For the periodic construction, its strong density limit and its positive moment functionals, Riesz representation gives probability measures $\mu_t$ on the torus. The resulting curve is narrowly continuous and represents all continuous-test moments:

$$
\mu_t\in\mathcal P(\mathbb T^2),\qquad
\int_{\mathbb T^2}\phi\,d\mu_t=\mathcal M_t(\phi),
\qquad t\longmapsto\mu_t\ \text{is narrowly continuous}.
$$

**Scope:** reusable after extracting the interfaces.

**Limitations.** The module constructs the positive moment functionals from its chosen approximations; an independent generic moment problem is not an input-free consequence.

**Lean declarations:**

- `LSV.SelectedFiniteDensitySequence.torusMoment_riesz_probability` — [LSV/ConstructedTorusProbabilityCurve.lean:11](LSV/ConstructedTorusProbabilityCurve.lean#L11).
- `LSV.SelectedFiniteDensitySequence.torusLaw_continuous` — [LSV/ConstructedTorusProbabilityCurve.lean:36](LSV/ConstructedTorusProbabilityCurve.lean#L36).

### 19. Uniform entry for a Riccati differential inequality

**Mathematical statement.** Suppose $c>0$, $C\ge0$ and $I\ge0$ is differentiable on $(0,T)$, with $I'\le-cI^2+C(1+I)$. Then, independently of the initial value:

$$
I(t)\le\frac{2\exp\{2c(1+C/c)+C\}}{c}
\left(1+\frac1t\right),\qquad 0<t<T.
$$

**Scope:** general.

**Limitations.** This statement is differentiable on the open interval. The BV entropy entry theorem is a separate result.

**Lean declarations:**

- `LSV.riccati_uniform_entry` — [LSV/RiccatiUniformEntry.lean:68](LSV/RiccatiUniformEntry.lean#L68).

## Conditioning and fluxes

### 20. Transporting conditional expectations through equality in law

**Mathematical statement.** Let $(X,Y)$ have joint law $\kappa$ on a finite measure space, and let $Z=(Z_1,Z_2)$ on another finite measure space $\mu$ have that same joint law. If $V$ and $M\circ\pi_1$ are measurable and integrable, a conditional-expectation identity under $\kappa$ transports to $\mu$:

$$
\mathbb E_\kappa[V\mid\pi_1]=M\circ\pi_1
\quad\Longrightarrow\quad
\mathbb E_\mu[V(Z)\mid Z_1]=M(Z_1)\quad\mu\text{-a.e.}
$$

**Scope:** general.

**Limitations.** Equality of the joint laws and the stated integrability are required; the second probability space need not have a density.

**Lean declarations:**

- `LSV.conditionalExpectation_of_pair_law` — [LSV/ConditionalExpectationLawTransport.lean:11](LSV/ConditionalExpectationLawTransport.lean#L11).

### 21. Positive and inverse moments of a normalized ratio

**Mathematical statement.** On a probability space, let $v>0$ a.e., $v\in L^1$ and $v^\beta,v^{-\beta}\in L^1$ for $\beta\ge1$. Put $w=v/\mathbb E[v]$. Both normalized moments are integrable and satisfy:

$$
\max\{\mathbb E[w^\beta],\mathbb E[w^{-\beta}]\}
\le\mathbb E[v^\beta]\,\mathbb E[v^{-\beta}].
$$

**Scope:** general.

**Limitations.** The moments on the right are genuine hypotheses. Conditional versions apply this estimate fibre by fibre.

**Lean declarations:**

- `LSV.probability_calibrated_ratio_moments` — [LSV/ProbabilityCalibratedRatioMoments.lean:13](LSV/ProbabilityCalibratedRatioMoments.lean#L13).

### 22. Invariance under a multiplier of the conditioning variable

**Mathematical statement.** Let $V\in L^1$, $X$ measurable, $M=\mathbb E[V\mid X]$ a.e., and choose a version $M>0$ everywhere. For a positive, bounded, measurable $h:\mathbb R\to\mathbb R$, the scaled variables remain integrable and:

$$
\mathbb E[h(X)V\mid X]=h(X)M,
\qquad
\frac{h(X)V}{h(X)M}=\frac VM.
$$

**Scope:** general.

**Limitations.** No derivative or uniform positive lower bound for h is imposed. Its upper bound is used for integrability.

**Lean declarations:**

- `LSV.conditional_variance_bounded_price_multiplier` — [LSV/ConditionalVarianceMultiplier.lean:38](LSV/ConditionalVarianceMultiplier.lean#L38).

### 23. Strong convergence of the calibrated flux

**Mathematical statement.** On a product of s-finite measure spaces, let $p_n,p\ge0$ be integrable, with marginals $q_n,q$. Let $V_n,V$ be positive wherever their respective densities are nonzero, with integrable weighted densities. Assume $q>0$ a.e. and both linear $L^1$ convergences below. Define $M_n=\int V_np_n\,d\nu/q_n$, $M=\int Vp\,d\nu/q$, using the theorem's conventions on exceptional fibres. Then:

$$
p_n\to p,\quad V_np_n\to Vp\quad\text{in }L^1(\mu\otimes\nu)
\quad\Longrightarrow\quad
\frac{V_np_n}{M_n}\longrightarrow\frac{Vp}{M}
\quad\text{in }L^1(\mu\otimes\nu).
$$

**Scope:** general on product measure spaces.

**Limitations.** Flux mass conservation closes the Scheffé argument. No uniform lower denominator bound is assumed; positivity of the limiting marginal is explicit.

**Lean declarations:**

- `LSV.Calibration.flux_L1_tendsto` — [LSV/CalibratedFluxConvergence.lean:121](LSV/CalibratedFluxConvergence.lean#L121).

### 24. Mixed-flux convergence with unbounded multipliers

**Mathematical statement.** Let $f_n,g_n,f,g\ge0$ be integrable, with $f_n\to f$ and $g_n\to g$ in $L^1$. Let $c_n\to c$ a.e., with a.e. strongly measurable multipliers. If, for some $s>1$, the integrable quantities $|c_n|^{2s}g_n$ have uniformly bounded integrals, then:

$$
\sup_n\int |c_n|^{2s}g_n\,d\mu<\infty
\quad\Longrightarrow\quad
c_n\sqrt{f_n}\sqrt{g_n}\longrightarrow c\sqrt f\sqrt g
\quad\text{in }L^1(\mu).
$$

**Scope:** general.

**Limitations.** The formal theorem also supplies an explicit uniform mass bound for f_n, which is compatible with its L1 convergence. The weighted moment is not omitted.

**Lean declarations:**

- `LSV.unbounded_mixed_flux_L1_tendsto` — [LSV/UnboundedMixedFluxConvergence.lean:63](LSV/UnboundedMixedFluxConvergence.lean#L63).

### 25. A measurable positive completion of the conditional moment

**Mathematical statement.** For measurable $p,V$ on a product of s-finite measure spaces, let $p\ge0$, $p,Vp\in L^1$, and $V>0$ where $p\ne0$. Write $q(x)=\int p(x,y)\,d\nu$ and $A(x)=\int V(x,y)p(x,y)\,d\nu$. Complete $A/q$ by $1$ whenever its value is not positive. This defines a finite positive measurable $M$ and preserves calibration:

$$
M(x)=\begin{cases}A(x)/q(x),&A(x)/q(x)>0,\\1,&\text{otherwise},\end{cases}
\qquad
\int\frac{V(x,y)p(x,y)}{M(x)}\,d\nu(y)=q(x)
\quad\mu\text{-a.e.}
$$

**Scope:** general on product measure spaces.

**Limitations.** The flux is integrable and its total mass equals that of p. No strictly positive marginal or uniform denominator lower bound is added; the exceptional zero fibres are handled explicitly.

**Lean declarations:**

- `LSV.Calibration.completedConditionalMoment_measurable` — [LSV/BorelCompletedCalibration.lean:23](LSV/BorelCompletedCalibration.lean#L23).
- `LSV.Calibration.completedConditionalMoment_calibration` — [LSV/BorelCompletedCalibration.lean:80](LSV/BorelCompletedCalibration.lean#L80).

## Scalar diffusions and PDEs

### 26. Strong existence for the scalar target diffusion

**Mathematical statement.** Let $a$ be Borel, $0<a_-\le a\le a_+$, with its first two weak spatial derivatives essentially bounded and the chosen continuous spatial representative at a.e. time. On any prescribed Brownian filtered probability space, for any time-zero measurable initial variable $\xi$ with prescribed probability law, there is a measurable solution map $F$ producing the scalar solution. The construction uses the relative completion of the filtration.

$$
Z=F(\xi,W),\qquad
dZ_t=-\tfrac12a(t,Z_t)\,dt+\sqrt{a(t,Z_t)}\,dW_t,
\qquad Z_0=\xi.
$$

**Scope:** scalar, bounded uniformly positive coefficient.

**Limitations.** This concerns the scalar target equation. It does not establish strong existence for the coupled nonlinear LSV system.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.scalarSDE_exists_strong_solution` — [LSV/ScalarStrongExistence.lean:51](LSV/ScalarStrongExistence.lean#L51).

### 27. Pathwise uniqueness for the scalar diffusion

**Mathematical statement.** Under the same coefficient assumptions as scalar strong existence, two scalar Itô solutions $X,Y$ on the same filtered probability space, driven by the same Brownian motion and agreeing initially a.s., are indistinguishable:

$$
X_0=Y_0\ \text{a.s.}\quad\Longrightarrow\quad
\mathbb P\bigl(X_t=Y_t\ \text{for every }t\in[0,T]\bigr)=1.
$$

**Scope:** scalar.

**Limitations.** No uniqueness for the conditional quotient or for the coupled LSV system follows from this scalar statement.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.scalarSDE_pathwise_unique_of_brownian` — [LSV/ScalarWeakExistenceUniqueness.lean:15](LSV/ScalarWeakExistenceUniqueness.lean#L15).

### 28. Strong stability of the concrete scalar approximations

**Mathematical statement.** Let $Z^n$ solve the scalar equation for the concrete approximating coefficients $a_n$, and let $Z$ solve the target equation under the scalar coefficient assumptions above, with the same continuous square-integrable unit-clock martingale driver. If the initial differences are in $L^2$ and tend to zero in $L^2$, then:

$$
\mathbb E|Z_0^n-Z_0|^2\to0
\quad\Longrightarrow\quad
\mathbb E\!\left[\sup_{0\le t\le T}|Z_t^n-Z_t|^2\right]\to0.
$$

**Scope:** scalar.

**Limitations.** The coefficients are the project's concrete scalar approximations, not an arbitrary sequence without consistency assumptions. No absolute second moment of the initial state is imposed.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.scalarApproximation_strong_L2_convergence` — [LSV/ScalarApproximationStability.lean:24](LSV/ScalarApproximationStability.lean#L24).

### 29. Uniqueness of scalar probability-valued Fokker–Planck curves

**Mathematical statement.** Let $a$ be Borel with $0<a_-\le a(t,x)\le a_+$ on $[0,T]\times\mathbb R$. If narrowly continuous probability curves $\mu_t,\nu_t$ have the same initial law and satisfy the same weak equation against every smooth compact spatial test, then they coincide at every time:

$$
L_t\phi(x)=\frac{a(t,x)}2\bigl(\phi''(x)-\phi'(x)\bigr),\qquad
\partial_t\mu=L_t^*\mu,\quad\partial_t\nu=L_t^*\nu,
\quad\mu_0=\nu_0
\quad\Longrightarrow\quad\mu_t=\nu_t\ (0\le t\le T).
$$

**Scope:** scalar.

**Limitations.** The coefficient is merely Borel here, but the precise scalar operator is fixed. This is not uniqueness for arbitrary nonlinear Fokker–Planck equations.

**Lean declarations:**

- `LSV.scalar_fokkerPlanck_probability_curve_unique` — [LSV/ScalarFokkerPlanckUniqueness.lean:16](LSV/ScalarFokkerPlanckUniqueness.lean#L16).

### 30. Uniform moments of the scalar score

**Mathematical statement.** Let $q$ be the positive smooth periodic scalar density in SmoothPeriodicScalarCurve. Assume $a\ge a_->0$ and $|a_x|+|a_{xx}|\le K$. For every $p>0$, choosing an integer $n$ with $p<2n$ yields a constant independent of the period and initial density such that:

$$
\int_0^{L_x}q(t,x)\,|\partial_x\log q(t,x)|^p\,dx
\le C_{p,a_-,K,n}\bigl(1+t^{-p/2}\bigr),\qquad 0<t\le T.
$$

**Scope:** periodic scalar.

**Limitations.** The exact Lean bound displays the score-ladder constant and the chosen interpolation index n.

**Lean declarations:**

- `LSV.SmoothPeriodicScalarCurve.score_all_moments_uniform` — [LSV/ScalarScoreAllMoments.lean:66](LSV/ScalarScoreAllMoments.lean#L66).

### 31. A positive scalar density and Gaussian kernel representation

**Mathematical statement.** Under the scalar spatial regularity and ellipticity assumptions, the concrete Euler laws admit a continuous-path subsequential limit with the prescribed initial marginal. Its time marginals have the proved score-density and frozen-Duhamel structures. For a Lipschitz representative $\widehat a$ of $a$, there is a positive Gaussian scalar kernel and the mixture representation below; the same path law supports a Brownian driver solving the scalar Itô equation.

$$
\mathcal L(Z_t)(dx)=q_t(x)\,dx,\qquad
q_t(x)=\int k_{\widehat a}(t,z,x)\,\mu_0(dz),\qquad
k_{\widehat a}(t,z,x)>0\quad(t>0).
$$

**Scope:** scalar.

**Limitations.** Gaussian bounds and their precise time domain are those of HasPositiveGaussianScalarKernel. This is not the full multidimensional Aronson theorem for arbitrary measurable matrices.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.scalarEuler_exists_positive_gaussian_density` — [LSV/ScalarEulerPositiveGaussianDensity.lean:57](LSV/ScalarEulerPositiveGaussianDensity.lean#L57).

### 32. Uniform Gaussian moments for the actual factor approximations

**Mathematical statement.** For the original G0 data and an initial factor budget $\int e^{2\lambda y^2}\,d\mu_0<\infty$, $\lambda>0$, there are $\kappa>0$ and $B<\infty$ chosen before the approximation index and finite-system limits. Every actual periodic strong limit satisfies, in the centred factor coordinate $y_n$:

$$
\sup_n\sup_{0\le t\le T}\int e^{\kappa y_n^2}\,d\mu_t^n\le B,
\qquad
\int_0^T\!\int e^{\kappa y_n^2}p_n\le TB.
$$

**Scope:** specific to the G0 construction.

**Limitations.** No derivative of the factor drift and no moment of the initial price is introduced.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.classical_actual_uniform_gaussian` — [LSV/Classical/OriginalUniformGaussian.lean:58](LSV/Classical/OriginalUniformGaussian.lean#L58).

### 33. Uniform C3 Gaussian envelopes after time averaging

**Mathematical statement.** Fix a valid G0 construction, its generator fluxes, a regularization $\varepsilon>0$ and a localization index $n$. The normalized Euler Gaussian source $\Psi_{\varepsilon,n,t,h}(x,z)$ has a common derivative envelope for $k\le3$, $t\in[0,T]$ and $0<h\le T$. Both $G$ and $\|z\|^3G$ are integrable.

$$
\|D_x^k\Psi_{\varepsilon,n,t,h}(x,z)\|
\le G(z)=B(1+\|z\|)^6e^{-\gamma\|z\|^2},
\qquad B,\gamma>0,\quad 0\le k\le3.
$$

**Scope:** analytic approximation tool.

**Limitations.** B and gamma may depend on the fixed regularization and localization. No time regularity of the original coefficients is introduced.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.WholeSpaceDensityCurve.normalizedEulerGaussianSource_uniform_derivative_envelope` — [LSV/Classical/WholeSpaceGaussianEulerProfileEnvelope.lean:20](LSV/Classical/WholeSpaceGaussianEulerProfileEnvelope.lean#L20).

### 34. Uniqueness for singular Volterra inequalities

**Mathematical statement.** Let $f\ge0$ be bounded on $[0,T]$ and suppose $f(t)\le\int_0^tK(t,s)f(s)\,ds$, with nonnegative kernels and the stated integrabilities. If there are $h>0$ and $\theta<1$ such that $\int_a^tK(t,s)\,ds\le\theta$ whenever $0\le a\le t\le T$ and $t-a\le h$, then $f=0$. In particular, for measurable bounded nonnegative $f$ and $C\ge0$:

$$
f(t)\le C\int_0^t(t-s)^{-1/2}f(s)\,ds
\quad\Longrightarrow\quad f(t)=0\quad(0\le t\le T).
$$

**Scope:** general.

**Limitations.** The implication does not provide a Duhamel formula; applications must establish their own Volterra inequality.

**Lean declarations:**

- `LSV.volterra_zero_of_short_interval_mass` — [LSV/ScalarVolterraUniqueness.lean:45](LSV/ScalarVolterraUniqueness.lean#L45).
- `LSV.volterra_half_power_zero` — [LSV/ScalarVolterraUniqueness.lean:123](LSV/ScalarVolterraUniqueness.lean#L123).

## LSV constructions and entropy

### 35. Smoothing a drift while preserving its one-sided bound

**Mathematical statement.** Let $b$ be measurable, belong to the stated sub-Gaussian growth class, and satisfy $yb(t,y)\le C_d(1+y^2)$. The concrete cut-off and convolution construction gives smooth $b_n$ with a common one-sided constant and a.e. convergence:

$$
\exists D\ge0\quad\forall n,t,y,\quad
yb_n(t,y)\le D(1+y^2),\qquad
b_n\longrightarrow b\quad\text{a.e.}
$$

**Scope:** reusable diffusion approximation.

**Limitations.** No derivative of the original drift is assumed; its G0 growth assumption is retained.

**Lean declarations:**

- `LSV.smoothedFactorDrift_uniform_one_sided` — [LSV/ConcreteDriftApproximation.lean:128](LSV/ConcreteDriftApproximation.lean#L128).
- `LSV.smoothedFactorDrift_ae_tendsto` — [LSV/ConcreteDriftApproximation.lean:157](LSV/ConcreteDriftApproximation.lean#L157).

### 36. Centred entropy dissipation on the torus

**Mathematical statement.** For smooth positive TorusLSVData, write $\zeta=\log(p/q)$, $w=V/M$, $f=\partial_x\log(p/q)$, $m=q^{-1}\int wpf\,dy$, $A=\sqrt{aw}(f-m)$ and $B=\eta\partial_y\log p$. Let $\mathcal D=\iint p(A^2+B^2)$, and let $H,J,H_x$ be the module's explicit source integrals. If $|\rho|\le\rho_*<1$ and $\alpha=1-\rho_*$, then:

$$
\iint\zeta\,\mathcal L^*p+\frac{\alpha}{8}\mathcal D
\le\frac{2H+J/2+H_x/2}{\alpha}.
\qquad
\text{If }V=V(y):\quad
\iint\zeta\,\mathcal L^*p+\frac{\alpha}{4}\mathcal D
\le\frac{2H+J/2}{\alpha}.
$$

**Scope:** specific to conditional LSV structure.

**Limitations.** This is the smooth periodic inequality. The exact source definitions are in TorusEntropy.lean; passage to weak limits uses separate convergence results.

**Lean declarations:**

- `LSV.TorusLSVData.centered_entropy_inequality` — [LSV/TorusEntropy.lean:236](LSV/TorusEntropy.lean#L236).
- `LSV.TorusLSVData.centered_entropy_inequality_price_independent` — [LSV/TorusEntropy.lean:402](LSV/TorusEntropy.lean#L402).

### 37. Time differentiation of conditional entropy

**Mathematical statement.** For a positive auxiliary density $p(t,x,y)$ with jointly continuous $p$ and $\partial_tp$ on the compact spatial rectangle, put $q(t,x)=\int p(t,x,y)\,dy$. Its conditional entropy has the derivative below. If $\partial_tp=\mathcal L^*p$ at the time considered, the torus entropy estimate gives the corresponding differential inequality, with all source quantities from the same density.

$$
\mathcal E(t)=\iint p(t,x,y)\log\frac{p(t,x,y)}{q(t,x)}\,dx\,dy,
\qquad
\mathcal E'(t)=\iint\partial_tp(t,x,y)\log\frac{p(t,x,y)}{q(t,x)}\,dx\,dy,
\qquad
\mathcal E'+\frac{\alpha}{8}\mathcal D\le\frac{2H+J/2+H_x/2}{\alpha}.
$$

**Scope:** specific to conditional LSV structure.

**Limitations.** No coefficient time derivative is used. This smooth auxiliary result is not by itself a time chain rule for arbitrary weak solutions.

**Lean declarations:**

- `LSV.SmoothEntropyCurve.entropy_derivative` — [LSV/TimeEntropy.lean:127](LSV/TimeEntropy.lean#L127).
- `LSV.SmoothEntropyCurve.classical_entropy_inequality` — [LSV/TimeEntropy.lean:166](LSV/TimeEntropy.lean#L166).

### 38. A positive nonlinear finite step with prescribed marginal

**Mathematical statement.** For the admissible periodic coefficients, a smooth positive unit-mass scalar step $q$ satisfying its implicit scalar equation, positive step and penalty parameters $\tau,\kappa$, and a smooth periodic finite independent basis $(B_i)$, there are coefficients $c_i$ and a positive joint density with the prescribed marginal. The penalized finite residual vanishes exactly.

$$
p_c(x,y)=q(x)\frac{\exp(\sum_i c_iB_i(x,y))}
{\int_0^{L_y}\exp(\sum_i c_iB_i(x,z))\,dz},
\qquad
\int p_c\,dy=q,\quad\iint p_c=1,\quad
R_{\tau,\kappa}(c)=0.
$$

**Scope:** Galerkin construction.

**Limitations.** The scalar step equation and basis independence remain hypotheses. Finite-dimensional existence is not a convergence theorem for Newton iteration.

**Lean declarations:**

- `LSV.PeriodicLSVCoefficients.finite_periodic_probability_step` — [LSV/FinitePeriodicStep.lean:88](LSV/FinitePeriodicStep.lean#L88).

### 39. Periodic weak existence and a continuous law curve

**Mathematical statement.** For a SmoothPeriodicScalarCurve with its smooth factor-time profile, there are a nonnegative occupation density $p$ and a narrowly continuous probability curve $\mu_t$ on the torus. They have the prescribed initial law and scalar marginal, and satisfy the weak joint Fokker–Planck equation with the actual limiting generator.

$$
\mu_0=\mu_0^{\mathrm{given}},\qquad
(\pi_x)_\#\mu_t=q_t,\qquad
dt\,\mu_t=p\,dt\,dx\,dy,\qquad
\partial_tp=\mathcal L_p^*p,\qquad
\int_0^T\!\iint p=T.
$$

**Scope:** periodic LSV construction.

**Limitations.** The law statement is expressed in normalized torus coordinates and the density in its rectangle coordinates. The exact theorem supplies the change of coordinates and weak test formulation.

**Lean declarations:**

- `LSV.SmoothPeriodicScalarCurve.exists_periodic_probability_curve` — [LSV/PeriodicProbabilityCurveExistence.lean:15](LSV/PeriodicProbabilityCurveExistence.lean#L15).

## Probability and stochastic calculus

### 40. Doob's continuous-time L2 maximal inequality

**Mathematical statement.** Let $M$ be a continuous square-integrable real martingale on a compact ordered time domain, represented by a measurable continuous-path random variable. Assume the monotone finite grids in the theorem approximate every time and end at the same terminal time $T$. Then:

$$
\mathbb E\Bigl[\sup_t|M_t|^2\Bigr]\le4\mathbb E|M_T|^2,
\qquad
\varepsilon^2\mathbb P\!\left(\sup_t|M_t|\ge\varepsilon\right)
\le4\mathbb E|M_T|^2\quad(\varepsilon>0).
$$

**Scope:** general.

**Limitations.** The grid approximation properties are explicit inputs to the abstract statement; compact-horizon applications instantiate them.

**Lean declarations:**

- `LSV.continuous_martingale_square_maximal` — [LSV/DoobL2Continuous.lean:65](LSV/DoobL2Continuous.lean#L65).
- `LSV.continuous_martingale_maximal_probability` — [LSV/DoobL2Continuous.lean:101](LSV/DoobL2Continuous.lean#L101).

### 41. Fourth moments from a bounded-speed quadratic clock

**Mathematical statement.** On a finite horizon, let $M$ and $M^2-A$ be true martingales, with continuous $M,A$ and $M_0=0$ a.s. Suppose, for some $L>0$, that $A_t-A_s\le L^2(t-s)$ for all paths and $s\le t$. Then:

$$
\mathbb E|M_t-M_s|^4\le8L^4(t-s)^2,
\qquad 0\le s\le t\le T.
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The constant is not claimed optimal. The implementation currently uses an LSV data parameter only to index the finite horizon.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.continuous_bounded_speed_clock_fourth_bound` — [LSV/ContinuousMartingaleLipschitzClockFourth.lean:111](LSV/ContinuousMartingaleLipschitzClockFourth.lean#L111).

### 42. Lévy's Brownian characterization

**Mathematical statement.** Let $M$ be a continuous true martingale on $[0,T]$, $M_0=0$ a.s., and suppose $M_t^2-t$ is a true martingale for the same filtration. Then $M$ is Brownian relative to that filtration; its Gaussian increment laws and independence from the past are conclusions.

$$
M_t-M_s\sim\mathcal N(0,t-s),\qquad
M_t-M_s\ \perp\!\!\!\perp\ \mathcal F_s
\quad(0\le s\le t\le T).
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** This finite-horizon statement assumes true martingales; localized reconstruction supplies the applications to local drivers.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.finiteHorizonBrownian_of_continuous_unit_clock` — [LSV/LocalizedLevyCharacterization.lean:76](LSV/LocalizedLevyCharacterization.lean#L76).

### 43. Gaussian independence from tested characteristic functions

**Mathematical statement.** Let $X$ be measurable, $v\ge0$, and let $\mathcal G$ be a sub-sigma-algebra. If the following identity holds for every real $\theta$ and every bounded strongly $\mathcal G$-measurable complex random variable $H$, then $X$ is Gaussian and independent of $\mathcal G$.

$$
\mathbb E[e^{i\theta X}H]=e^{-v\theta^2/2}\mathbb E[H]
\quad\Longrightarrow\quad
X\sim\mathcal N(0,v),\qquad \sigma(X)\perp\!\!\!\perp\mathcal G.
$$

**Scope:** general.

**Limitations.** The tested characteristic-function identity is an input here; the Lévy application proves it from the martingale assumptions.

**Lean declarations:**

- `LSV.gaussian_independent_of_tested_characteristic` — [LSV/GaussianCharacteristicIndependence.lean:66](LSV/GaussianCharacteristicIndependence.lean#L66).

### 44. Isometry of the constructed Itô integral

**Mathematical statement.** Let $W$ and $W^2-t$ be martingales, with $W_t\in L^2$, and let $J$ satisfy the project\'s IsUniformGridItoIntegral construction for an integrand $F$. Its bounded measurable integrand and adapted elementary approximations are part of that predicate. For every prefix of the horizon:

$$
J_t=\int_0^tF_s\,dW_s,
\qquad
\mathbb E|J_t|^2=\mathbb E\int_0^t|F_s|^2\,ds
\quad(0\le t\le T).
$$

**Scope:** reusable after extracting the interfaces.

**Limitations.** The completed integral is constructed from elementary sums. The separate uniform-grid and localized uniqueness modules prove uniqueness in their stated classes; no general semimartingale calculus is asserted.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.IsUniformGridItoIntegral.isometry` — [LSV/UniformGridItoIsometry.lean:67](LSV/UniformGridItoIsometry.lean#L67).

### 45. Two Brownian drivers and inverse integral reconstruction

**Mathematical statement.** Let $L,R$ be the module's positive local bracket drivers, with strictly positive progressive bracket densities $a,b$. Suppose their cross compensator is $C_t=\int_0^t\rho_s\sqrt{a_sb_s}\,ds$, where $|\rho|\le1$ is progressive, $C$ is continuous and $LR-C$ is a local martingale. On the relatively completed filtration there are Brownian motions $W,B$ and constructed local Itô integrals recovering both drivers:

$$
L_t=\int_0^t\sqrt{a_s}\,dW_s,\qquad
R_t=\int_0^t\sqrt{b_s}\,dB_s,
\qquad
W_tB_t-\int_0^t\rho_s\,ds\ \text{is a martingale}.
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The equalities hold simultaneously in time a.s. Driver existence and the bracket hypotheses are inputs here; no uniform positive lower bound or extra inverse moment is added.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.local_drivers_exists_global_brownian_reconstruction` — [LSV/LocalizedGlobalBrownianReconstruction.lean:18](LSV/LocalizedGlobalBrownianReconstruction.lean#L18).

### 46. Continuous versions and relative filtration completion

**Mathematical statement.** Let $M$ be strongly adapted and a local martingale on a finite horizon, with a.s. continuous paths and an everywhere-zero initial value. On the relative completion $\overline{\mathcal F}$ there exists an everywhere-continuous strongly adapted local martingale version $V$ such that:

$$
V_0=0,\qquad
\mathbb P\bigl(V_t=M_t\ \text{for every }t\in[0,T]\bigr)=1.
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The result constructs the version and uses relative completion; it does not silently assume the original filtration is complete.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.local_martingale_exists_regular_continuous_version` — [LSV/LocalMartingaleContinuousVersion.lean:16](LSV/LocalMartingaleContinuousVersion.lean#L16).

### 47. Continuous optional sampling with L1 control

**Mathematical statement.** Let $M$ be a true martingale with continuous paths on $[0,T]$, and let $\tau$ be a stopping time valued in $[0,T]$. The stopped value is the conditional expectation of the terminal value:

$$
M_\tau=\mathbb E[M_T\mid\mathcal F_\tau]\qquad\text{a.s.}
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The compact horizon, true-martingale integrability and continuity are retained; this is not unrestricted optional sampling.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.continuous_martingale_stopped_condExp` — [LSV/LocalizedOptionalSamplingL1.lean:62](LSV/LocalizedOptionalSamplingL1.lean#L62).

### 48. Common bounded localizers for two local martingales

**Mathematical statement.** Let $M^1,M^2$ be continuous strongly adapted local martingales on $[0,T]$, both zero initially. There are common stopping times $\sigma_n$, increasing a.s. and eventually equal to $T$ on a full-measure set, such that both stopped processes are bounded true martingales:

$$
\sup_{t\le T}|M^i_{t\wedge\sigma_n}|\le n+1\quad(i=1,2),
\qquad
M^{i,\sigma_n}\ \text{is a martingale}.
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The local martingale property is an input; quadratic compensators are not required to construct these common stopping times.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.continuous_local_martingale_pair_common_bounded_stops` — [LSV/ContinuousMartingalePairBoundedStops.lean:63](LSV/ContinuousMartingalePairBoundedStops.lean#L63).

### 49. A martingale multiplied by an L1 primitive

**Mathematical statement.** Let $M$ be a continuous true martingale bounded by a deterministic constant, and let $U$ be progressive with $\mathbb E\int_0^T|U_s|\,ds<\infty$. Setting $A_t=\int_0^tU_s\,ds$, the following process is a true martingale:

$$
N_t=A_tM_t-\int_0^tU_sM_s\,ds.
$$

**Scope:** general, currently indexed by d.T.

**Limitations.** The argument uses conditional expectations and Fubini; an Itô integral of U is not a premise. The boundedness of M belongs to the localized application.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.martingalePrimitiveProduct_martingale` — [LSV/MartingalePrimitiveProduct.lean:160](LSV/MartingalePrimitiveProduct.lean#L160).

### 50. From compact martingale tests to localized smooth tests

**Mathematical statement.** For the planar Borel generator and a probability law $P$ on continuous paths, assume the compact smooth test generators are occupation-integrable and their compensated processes are true martingales. Then every smooth, possibly unbounded spatial test has a compensated local martingale:

$$
\phi(Z_t)-\phi(Z_0)-\int_0^tL_s\phi(Z_s)\,ds
\quad\text{is a local martingale},\qquad\phi\in C^\infty(\mathbb R^2).
$$

**Scope:** reusable for planar martingale problems.

**Limitations.** Spatial exit times supply localization. A path law is an input here; this result alone is not a superposition theorem.

**Lean declarations:**

- `LSV.OriginalLSVCoefficientValues.planar_smooth_generator_local_martingale_of_compact_tests` — [LSV/PlanarCompactTestLocalization.lean:167](LSV/PlanarCompactTestLocalization.lean#L167).

### 51. Path-space tightness from fourth moments

**Mathematical statement.** Let $P_i$ be probability laws on $C([0,1],\mathbb R)$ with the same arbitrary initial law $\mu_0$. If there is $C\ge0$ such that the nonnegative fourth-moment integrals satisfy the following increment bound, then the family is tight:

$$
(e_0)_\#P_i=\mu_0,\qquad
\sup_i\int|x(t)-x(s)|^4\,P_i(dx)\le C|t-s|^2
\quad\Longrightarrow\quad \{P_i\}_i\text{ is tight}.
$$

**Scope:** general.

**Limitations.** No moment of the initial law is required. The implemented time interval is [0,1].

**Lean declarations:**

- `LSV.continuousPath_isTight_of_fourth_moment` — [LSV/ContinuousPathMomentTightness.lean:102](LSV/ContinuousPathMomentTightness.lean#L102).

### 52. Tightness by uniform approximation in probability

**Mathematical statement.** Let $E$ be a complete metric space with its Borel sigma-algebra, and let $X_i$ be measurable $E$-valued variables under probability laws $P_i$. Suppose that for every $r,\delta>0$ there are measurable $Y_i$ whose laws form a tight family and approximate all $X_i$ uniformly in probability. Then the laws of $X_i$ are tight.

$$
\forall r,\delta>0,\quad
\exists(Y_i)_i:\quad
\{\mathcal L_{P_i}(Y_i)\}_i\text{ tight},\qquad
\sup_iP_i\{d(X_i,Y_i)>r\}\le\delta
\quad\Longrightarrow\quad
\{\mathcal L_{P_i}(X_i)\}_i\text{ tight}.
$$

**Scope:** general.

**Limitations.** Completeness and the uniform quantifiers are explicit assumptions.

**Lean declarations:**

- `LSV.isTight_of_uniform_approximation_in_probability` — [LSV/TightnessUniformApproximation.lean:42](LSV/TightnessUniformApproximation.lean#L42).

### 53. Nonnegative local martingales with constant expectations

**Mathematical statement.** Let $X$ be a nonnegative strongly adapted local martingale on the ordered time domain of the theorem, integrable at each deterministic time. Then $X$ is a supermartingale. If its expectations are constant, it is a true martingale.

$$
\mathbb E[X_t\mid\mathcal F_s]\le X_s\quad(s\le t),
\qquad
\bigl(\forall s\le t,\ \mathbb E[X_t]=\mathbb E[X_s]\bigr)
\quad\Longrightarrow\quad X\text{ is a martingale}.
$$

**Scope:** general.

**Limitations.** The formal result works over a finite measure space with the stated order and topology assumptions. No Novikov criterion is used.

**Lean declarations:**

- `LSV.nonnegative_local_martingale_supermartingale` — [LSV/NonnegativeLocalSupermartingale.lean:15](LSV/NonnegativeLocalSupermartingale.lean#L15).
- `LSV.nonnegative_local_martingale_of_constant_expectation` — [LSV/NonnegativeLocalSupermartingale.lean:81](LSV/NonnegativeLocalSupermartingale.lean#L81).

### 54. Adding an integrable initial variable to a local martingale

**Mathematical statement.** Let $X$ be a local martingale for the ordered filtered probability space of the theorem, and let $H\in L^1$ be strongly measurable at time zero. Adding this time-constant variable preserves local martingality:

$$
X_t\text{ local martingale},\quad H\in L^1(\mathcal F_0)
\quad\Longrightarrow\quad (X_t+H)_t\text{ local martingale}.
$$

**Scope:** general.

**Limitations.** The proof handles localizers that can be zero. Transfer to an adapted indistinguishable continuous version is proved separately in LocalMartingaleIndistinguishable.

**Lean declarations:**

- `LSV.local_martingale_add_initial` — [LSV/LocalMartingaleInitialShift.lean:13](LSV/LocalMartingaleInitialShift.lean#L13).

### 55. Brownian path laws and independence of the initial state

**Mathematical statement.** Let $W$ be Brownian for $\mathcal F$ on $[0,T]$ and let $\xi$ be real-valued and $\mathcal F_0$-measurable. For a continuous-path version of $W$, the initial state and the entire Brownian path are independent. For two such inputs with the same initial law, the joint input laws coincide.

$$
\xi\perp\!\!\!\perp W_{[0,T]},\qquad
\mathcal L(\xi)=\mathcal L(\widetilde\xi)
\quad\Longrightarrow\quad
\mathcal L(\xi,W_{[0,T]})=\mathcal L(\widetilde\xi,\widetilde W_{[0,T]}).
$$

**Scope:** general on a finite horizon.

**Limitations.** Brownian adaptation to the specified filtration is essential. No moment of the initial state is required.

**Lean declarations:**

- `LSV.FiniteHorizonBrownian.indep_initial_path` — [LSV/BrownianInputLaw.lean:30](LSV/BrownianInputLaw.lean#L30).
- `LSV.FiniteHorizonBrownian.input_identDistrib` — [LSV/BrownianInputLaw.lean:40](LSV/BrownianInputLaw.lean#L40).

## Reuse and interpretation

The most direct candidates for reuse are weighted-product convergence, strong
root convergence, transport of conditional expectations, tightness by uniform
approximation in probability, and the constant-expectation local-martingale
criterion. Some stochastic interfaces still carry an LSV parameter solely to
name the finite horizon; extracting independent modules would be separate work.

These are verified formal results, not a claim of 55 mathematically new theorems.
Their prior presence in Mathlib or the literature has not been audited here.
The scalar strong-existence and uniqueness results do not imply uniqueness or
strong existence for the coupled nonlinear LSV system. The finite construction
does not prove Newton convergence or an implemented calibration algorithm's
error rate. The current G0 terminal does not certify all Heston, E2, singular
variance, denominator-regularization or numerical branches of the book.

## Verification

The selected 71 representatives were checked by
`lake build LSV.FormalizedResultsInventoryAudit`. Their kernel axiom dependencies
are limited to `propext`, `Classical.choice` and `Quot.sound`: no `sorryAx` or
additional mathematical axiom occurs in those reports.

The [audit report](FORMALIZED_RESULTS_AUDIT.json) records exact names, source
locations and source-file hashes. Current publication checks and reproducible
instructions are in [verification](verification/README.md). The declaration CSV
is a navigation index, not an individual audit of all its entries.
