import LSV.FactorGeneratorPowers
import LSV.FactorPeriodicDrift

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Passage from finite Taylor balances to the exponential balance. The
source weights may be unbounded; only their integrability is used. This
lemma does not assume convergence of the sources or of the endpoint moments. -/
theorem exponential_moment_balance_of_taylor
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) (μa μb : Measure E)
    (f A B : Ω → ℝ) (fa fb : E → ℝ) (R Ra Rb : ℝ)
    (hf : AEStronglyMeasurable f ν) (hA : Integrable A ν) (hB : Integrable B ν)
    (hb : ∀ᵐ x ∂ν, |f x|≤R)
    (hfa : AEStronglyMeasurable fa μa) (hfb : AEStronglyMeasurable fb μb)
    (hμa : Integrable (fun _ : E => (1:ℝ)) μa)
    (hμb : Integrable (fun _ : E => (1:ℝ)) μb)
    (hba : ∀ᵐ x ∂μa, |fa x|≤Ra) (hbb : ∀ᵐ x ∂μb, |fb x|≤Rb)
    (he : ∀ n,
      (∫ x, exponentialPartial (n+2) (fb x) ∂μb)-
      (∫ x, exponentialPartial (n+2) (fa x) ∂μa)=
      ∫ x, A x*exponentialPartial (n+1) (f x)+B x*exponentialPartial n (f x) ∂ν) :
    Integrable (fun x => Real.exp (fa x)) μa ∧
    Integrable (fun x => Real.exp (fb x)) μb ∧
    Integrable (fun x => (A x+B x)*Real.exp (f x)) ν ∧
    (∫ x, Real.exp (fb x) ∂μb)-(∫ x, Real.exp (fa x) ∂μa)=
      ∫ x, (A x+B x)*Real.exp (f x) ∂ν := by
  obtain ⟨_,hia,hta⟩ := exponentialPartial_weighted_integral_tendsto
    μa fa (fun _ => 1) Ra 2 hfa hμa hba
  obtain ⟨_,hib,htb⟩ := exponentialPartial_weighted_integral_tendsto
    μb fb (fun _ => 1) Rb 2 hfb hμb hbb
  simp only [one_mul] at hia hib hta htb
  obtain ⟨_,his,hts⟩ := exponentialPartial_generator_integral_tendsto ν f A B R hf hA hB hb
  refine ⟨hia,hib,his,?_⟩
  exact tendsto_nhds_unique (htb.sub hta) (by simpa only [he] using hts)

/-- A nonpositive exponential generator gives monotonicity after the
Taylor passage, with no sign condition imposed on the finite Taylor tests. -/
theorem exponential_moment_le_of_balance
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ν : Measure Ω) (μa μb : Measure E)
    (f A B : Ω → ℝ) (fa fb : E → ℝ)
    (he : (∫ x, Real.exp (fb x) ∂μb)-(∫ x, Real.exp (fa x) ∂μa)=
      ∫ x, (A x+B x)*Real.exp (f x) ∂ν)
    (hn : ∀ᵐ x ∂ν, A x+B x≤0) :
    (∫ x, Real.exp (fb x) ∂μb)≤∫ x, Real.exp (fa x) ∂μa := by
  have hi : (∫ x, (A x+B x)*Real.exp (f x) ∂ν)≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hn] with x hx
    exact mul_nonpos_of_nonpos_of_nonneg hx (Real.exp_pos _).le
  linarith

/-- The final Gaussian comparison uses a common lower exponent, not a
torus-dependent supremum. Consequently a common initial exponential
bound yields the same Gaussian bound for every member of a family. -/
theorem gaussian_moment_le_of_exponential_bound
    {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (y U : E → ℝ) (κ l K : ℝ)
    (hy : AEStronglyMeasurable y μ)
    (hU : Integrable (fun x => Real.exp (l*U x)) μ)
    (hcomp : ∀ᵐ x ∂μ, κ*(y x)^2≤l*U x)
    (hbound : (∫ x, Real.exp (l*U x) ∂μ)≤K) :
    Integrable (fun x => Real.exp (κ*(y x)^2)) μ ∧
    (∫ x, Real.exp (κ*(y x)^2) ∂μ)≤K := by
  have hm : AEStronglyMeasurable (fun x => Real.exp (κ*(y x)^2)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (hy.pow 2))
  have hc : ∀ᵐ x ∂μ, Real.exp (κ*(y x)^2)≤Real.exp (l*U x) :=
    hcomp.mono (fun x hx => Real.exp_le_exp.mpr hx)
  have hi : Integrable (fun x => Real.exp (κ*(y x)^2)) μ := by
    apply hU.mono' hm
    filter_upwards [hc] with x hx
    simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hx
  exact ⟨hi,(integral_mono_ae hi hU hc).trans hbound⟩

/-- The exponent is independent of the period. The centered-domain
condition is exactly the geometric condition in the periodic Lyapunov
lower bound; no inverse coefficient moment is required here. -/
theorem periodic_riccati_gaussian_moment_bound
    {E : Type*} [MeasurableSpace E] (μ : Measure E) (y : E → ℝ)
    (ω C η l₀ T t K : ℝ) (hω : 0<ω) (hC : 0<C) (hl : 0<l₀)
    (ht : t∈Icc 0 T) (hy : AEStronglyMeasurable y μ)
    (hcenter : ∀ᵐ x ∂μ, |ω*y x|≤Real.pi/2)
    (hi : Integrable (fun x => Real.exp
      (factorRiccati C η l₀ t*factorPeriodicU ω (y x))) μ)
    (hm : (∫ x, Real.exp (factorRiccati C η l₀ t*factorPeriodicU ω (y x)) ∂μ)≤K) :
    let κ := (2/Real.pi)^2*factorRiccati C η l₀ T
    0<κ ∧ Integrable (fun x => Real.exp (κ*(y x)^2)) μ ∧
      (∫ x, Real.exp (κ*(y x)^2) ∂μ)≤K := by
  dsimp only
  obtain ⟨hlT,hlt⟩ := factorRiccati_uniform_lower C η l₀ T t hC hl ht
  have hpos : 0<(2/Real.pi)^2*factorRiccati C η l₀ T := by positivity
  refine ⟨hpos,?_⟩
  apply gaussian_moment_le_of_exponential_bound μ y (fun x => factorPeriodicU ω (y x))
    _ (factorRiccati C η l₀ t) K hy hi _ hm
  filter_upwards [hcenter] with x hx
  have hU := factorPeriodicU_lower ω (y x) hω hx
  have hm₁ := mul_le_mul_of_nonneg_left hU hlT.le
  have hm₂ := mul_le_mul_of_nonneg_right hlt (factorPeriodicU_positive ω (y x)).le
  nlinarith
end
end LSV
