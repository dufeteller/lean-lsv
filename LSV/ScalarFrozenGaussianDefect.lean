import LSV.ScalarFrozenGaussianEnvelope
import LSV.ScalarFrozenBackwardEquation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarGaussian_coefficient_scaling (lo hi T τ V α β γ : ℝ)
    (hlo : 0<lo) (hτ : 0<τ) (hτT : τ≤T) (hVlo : lo*τ≤V) (hVhi : V≤hi*τ)
    (hα : 0≤α) (hβ : 0≤β) (hγ : 0≤γ) :
    α/Real.sqrt V+β+γ*Real.sqrt V≤
      (α/Real.sqrt lo+(β+γ*Real.sqrt (hi*T))*Real.sqrt T)/Real.sqrt τ := by
  have hV : 0<V := (mul_pos hlo hτ).trans_le hVlo
  have hhi : 0<hi := (mul_pos_iff.mp (hV.trans_le hVhi)).elim (fun h=>h.1)
    (fun h=>False.elim (not_lt_of_ge hτ.le h.2))
  have hslo := Real.sqrt_pos.mpr hlo
  have hst := Real.sqrt_pos.mpr hτ
  have hS : Real.sqrt lo*Real.sqrt τ≤Real.sqrt V := by
    rw [← Real.sqrt_mul hlo.le]
    exact Real.sqrt_le_sqrt hVlo
  have h1 : α/Real.sqrt V*Real.sqrt τ≤α/Real.sqrt lo := by
    have hh := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hα (mul_pos hslo hst) hS) hst.le
    convert hh using 1
    field_simp
  have h2 : (β+γ*Real.sqrt V)*Real.sqrt τ≤
      (β+γ*Real.sqrt (hi*T))*Real.sqrt T := by
    apply mul_le_mul
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hVhi.trans (mul_le_mul_of_nonneg_left hτT hhi.le))) hγ))
      (Real.sqrt_le_sqrt hτT) hst.le
    positivity
  apply (le_div_iff₀ hst).mpr
  nlinarith

/-- Constant in the actual backward-defect bound, before multiplication by
the Lipschitz seminorm of a. It depends only on ellipticity and the horizon. -/
def scalarFrozenDefectConstant (lo hi T : ℝ) : ℝ :=
  Real.sqrt 2*((scalarGaussianPolynomialConstant 3+scalarGaussianPolynomialConstant 1)/Real.sqrt lo+
    ((scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0)/2+
      scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 1/2*Real.sqrt (hi*T))*
        Real.sqrt T)*scalarFrozenEnvelopeConstant lo hi T

theorem scalarFrozenDefectConstant_nonnegative (lo hi T : ℝ) :
    0≤scalarFrozenDefectConstant lo hi T := by
  unfold scalarFrozenDefectConstant scalarFrozenEnvelopeConstant scalarGaussianPolynomialConstant
  positivity

/-- The analytic estimate underlying the coefficient defect, also valid for
intermediate variances in the mean-value formula for two frozen kernels. -/
theorem scalarGaussian_generator_weighted_bound
    (lo hi T τ V x y : ℝ) (hlo : 0<lo) (hτ : 0<τ) (hτT : τ≤T)
    (hVlo : lo*τ≤V) (hVhi : V≤hi*τ) :
    |x-y| * (|scalarGaussianSecond (y+V/2) V x|+|scalarGaussianFirst (y+V/2) V x|)≤
      scalarFrozenDefectConstant lo hi T/Real.sqrt τ*
        gaussianPDFReal y (Real.toNNReal (4*hi*τ)) x := by
  have hV : 0<V := (mul_pos hlo hτ).trans_le hVlo
  let α := scalarGaussianPolynomialConstant 3+scalarGaussianPolynomialConstant 1
  let β := (scalarGaussianPolynomialConstant 2+scalarGaussianPolynomialConstant 0)/2+
    scalarGaussianPolynomialConstant 2
  let γ := scalarGaussianPolynomialConstant 1/2
  have hα : 0≤α := by dsimp [α,scalarGaussianPolynomialConstant]; positivity
  have hβ : 0≤β := by dsimp [β,scalarGaussianPolynomialConstant]; positivity
  have hγ : 0≤γ := by dsimp [γ,scalarGaussianPolynomialConstant]; positivity
  have hsc := scalarGaussian_coefficient_scaling lo hi T τ V α β γ
    hlo hτ hτT hVlo hVhi hα hβ hγ
  have hsum := add_le_add (scalarGaussianSecond_weighted_enlargement V x y hV)
    (scalarGaussianFirst_weighted_enlargement V x y hV)
  have hbound : |x-y| * (|scalarGaussianSecond (y+V/2) V x|+
      |scalarGaussianFirst (y+V/2) V x|)≤
        (Real.sqrt 2*(α/Real.sqrt V+β+γ*Real.sqrt V))*
          gaussianPDFReal (y+V/2) (Real.toNNReal (2*V)) x := by
    convert hsum using 1 <;> (try dsimp [α,β,γ]) <;> ring
  have he := scalarGaussian_shift_variance_envelope lo hi T τ V x y hlo
    hτ hτT hVlo hVhi
  have hcoeff : 0≤Real.sqrt 2*(α/Real.sqrt V+β+γ*Real.sqrt V) := by positivity
  have hcombined := hbound.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hsc (Real.sqrt_nonneg 2)) he
    (gaussianPDFReal_nonneg _ _ _) (by positivity))
  convert hcombined using 1
  dsimp [scalarFrozenDefectConstant,α,β,γ]
  ring

/-- The true coefficient defect has the weakly singular Gaussian bound
required by the parametrix. No fundamental solution or parametrix identity
is an assumption of this statement. -/
theorem scalarTerminalDefect_gaussian_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x y lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : LipschitzWith K (fun z=>a (s,z))) :
    |scalarTerminalDefect a s t x y|≤
      ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)/Real.sqrt (t-s)*
        gaussianPDFReal y (Real.toNNReal (4*hi*(t-s))) x := by
  let V := scalarFrozenVariance a s t y
  have hVb := scalarFrozenVariance_bounds a ha s t y lo hi hst.le (fun u hu=>hb u hu y)
  have hV : 0<V := scalarFrozenVariance_pos a ha s t y lo hi hst hlo (fun u hu=>hb u hu y)
  have h := scalarGaussian_generator_weighted_bound lo hi T (t-s) V x y hlo
    (sub_pos.mpr hst) hT hVb.1 hVb.2
  have hdef := scalarTerminalDefect_lipschitz_bound a s t x y K hK
  apply hdef.trans
  convert mul_le_mul_of_nonneg_left h (by positivity : 0≤(K:ℝ)/2) using 1 <;> ring

theorem scalarTerminalDefect_measurable_terminal
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x : ℝ) (hst : s≤t) :
    Measurable (scalarTerminalDefect a s t x) := by
  have hA := scalarFrozenVariance_measurable a ha s t hst
  have ha' : Measurable (fun y=>a (s,y)) := ha.comp (measurable_const.prodMk measurable_id)
  unfold scalarTerminalDefect scalarGaussianFirst scalarGaussianSecond
  fun_prop

/-- Integrating the common Gaussian yields the actual uniform spatial L1
budget of the defect. The variance depends on the integration variable;
it is the proved envelope, not a mass-one assertion for that variable
variance kernel, which justifies this bound. -/
theorem scalarTerminalDefect_integrable_L1_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (s t x lo hi T : ℝ)
    (hst : s<t) (hlo : 0<lo) (hT : t-s≤T)
    (hb : ∀ u∈Icc s t,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : LipschitzWith K (fun z=>a (s,z))) :
    Integrable (scalarTerminalDefect a s t x) ∧
      (∫ y,|scalarTerminalDefect a s t x y|)≤
        ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)/Real.sqrt (t-s) := by
  let C := ((K:ℝ)/2*scalarFrozenDefectConstant lo hi T)/Real.sqrt (t-s)
  let v := Real.toNNReal (4*hi*(t-s))
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨le_rfl,hst.le⟩ x).1.trans (hb s ⟨le_rfl,hst.le⟩ x).2)
  have hv : v≠0 := ne_of_gt (Real.toNNReal_pos.mpr (by have hτ := sub_pos.mpr hst; positivity))
  have he (y : ℝ) : gaussianPDFReal y v x=gaussianPDFReal x v y := by
    unfold gaussianPDFReal
    congr 2
    congr 1
    ring
  have hbound (y : ℝ) : |scalarTerminalDefect a s t x y|≤C*gaussianPDFReal x v y := by
    have h := scalarTerminalDefect_gaussian_bound a ha s t x y lo hi T hst hlo hT hb K hK
    change _≤C*gaussianPDFReal y v x at h
    rwa [he y] at h
  have hiG := (integrable_gaussianPDFReal x v).const_mul C
  have hI : Integrable (scalarTerminalDefect a s t x) :=
    hiG.mono' (scalarTerminalDefect_measurable_terminal a ha s t x hst.le).aestronglyMeasurable
      (ae_of_all _ hbound)
  refine ⟨hI,?_⟩
  have h := integral_mono_ae hI.abs hiG (ae_of_all _ hbound)
  simpa only [integral_const_mul,integral_gaussianPDFReal_eq_one x hv,mul_one] using h

end
end LSV
