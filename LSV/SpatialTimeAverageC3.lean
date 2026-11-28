import LSV.SpatialGaussianLocalizedC3Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- Measurability of the genuine spatial directional derivative in a
Borel time parameter is obtained from difference quotients. No time
continuity and no derivative measurability premise are used. -/
theorem spatialDirectionalPartial_time_aestronglyMeasurable
    (μ : Measure ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (hd : ∀ᵐt ∂μ, Differentiable ℝ (f t)) (v z : ℝ × ℝ) :
    AEStronglyMeasurable (fun t => spatialDirectionalPartial v (f t) z) μ := by
  apply aestronglyMeasurable_of_tendsto_ae (f := fun n : ℕ => fun t =>
    (n : ℝ) • (f t (z+(n : ℝ)⁻¹ • v)-f t z)) atTop
  · intro n
    exact ((hm _).sub (hm z)).const_smul (n : ℝ)
  · filter_upwards [hd] with t ht
    exact (ht z).hasFDerivAt.lim v (by
      simpa only [Real.norm_natCast] using
        (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop))

/-- The planar derivative is reconstructed from its two coordinate
directions; thus its time measurability also follows from that of f. -/
theorem spatialFDeriv_time_aestronglyMeasurable
    (μ : Measure ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (hd : ∀ᵐt ∂μ, Differentiable ℝ (f t)) (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun t => fderiv ℝ (f t) z) μ := by
  have hx := spatialDirectionalPartial_time_aestronglyMeasurable μ f hm hd (1,0) z
  have hy := spatialDirectionalPartial_time_aestronglyMeasurable μ f hm hd (0,1) z
  have he : (fun t => fderiv ℝ (f t) z) = fun t =>
      spatialDirectionalPartial (1,0) (f t) z • ContinuousLinearMap.fst ℝ ℝ ℝ+
      spatialDirectionalPartial (0,1) (f t) z • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext t
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.1 • ((1,0) : ℝ × ℝ)+v.2 • (0,1) := by ext <;> simp
    conv_lhs => rw [hv]
    simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,spatialDirectionalPartial,smul_eq_mul]
    change v.1*(fderiv ℝ (f t) z) (1,0)+v.2*(fderiv ℝ (f t) z) (0,1) =
      (fderiv ℝ (f t) z) (1,0)*v.1+(fderiv ℝ (f t) z) (0,1)*v.2
    ring
  rw [he]
  exact (hx.smul_const _).add (hy.smul_const _)

/-- A finite time average of uniformly bounded C1 fields is genuinely
C1. Its derivative is the integral of the actual derivatives. -/
theorem spatialIntegral_contDiff_one (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (B : ℝ) (hb : ∀ᵐt ∂μ, ContDiff ℝ 1 (f t) ∧
      ∀z, ‖f t z‖ ≤ B ∧ ‖fderiv ℝ (f t) z‖ ≤ B) :
    ContDiff ℝ 1 (fun z => ∫t, f t z ∂μ) ∧
      ∀z, fderiv ℝ (fun y => ∫t, f t y ∂μ) z = (∫t, fderiv ℝ (f t) z ∂μ) ∧
        SpatialC1BoundAt (fun y => ∫t, f t y ∂μ) z (μ.real univ*B) := by
  have hd : ∀ᵐt ∂μ, Differentiable ℝ (f t) :=
    hb.mono (fun t ht => ht.1.differentiable (by norm_num))
  have hdm (z) := spatialFDeriv_time_aestronglyMeasurable μ f hm hd z
  have hi (z) : Integrable (fun t => f t z) μ :=
    (integrable_const B).mono' (hm z) (hb.mono (fun t ht => (ht.2 z).1))
  have hdi (z) : Integrable (fun t => fderiv ℝ (f t) z) μ :=
    (integrable_const B).mono' (hdm z) (hb.mono (fun t ht => (ht.2 z).2))
  have hder (z) : HasFDerivAt (fun y => ∫t, f t y ∂μ)
      (∫t, fderiv ℝ (f t) z ∂μ) z := by
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := univ)
      (bound := fun _ => B) (Filter.univ_mem) (Filter.Eventually.of_forall hm)
      (hi z) (hdm z) (hb.mono (fun t ht x _ => (ht.2 x).2)) (integrable_const B)
      (hd.mono (fun t ht x _ => (ht x).hasFDerivAt))
  have hc : Continuous (fun z => ∫t, fderiv ℝ (f t) z ∂μ) :=
    continuous_of_dominated hdm (fun z => hb.mono (fun t ht => (ht.2 z).2))
      (integrable_const B) (hb.mono (fun t ht => ht.1.continuous_fderiv (by norm_num)))
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_,hc,hder⟩,?_⟩
  intro z
  refine ⟨(hder z).fderiv, (hder z).differentiableAt, ?_, ?_⟩
  · simpa only [integral_const,smul_eq_mul] using
      norm_integral_le_of_norm_le (integrable_const B) (hb.mono (fun t ht => (ht.2 z).1))
  · rw [(hder z).fderiv]
    simpa only [integral_const,smul_eq_mul] using
      norm_integral_le_of_norm_le (integrable_const B) (hb.mono (fun t ht => (ht.2 z).2))

end
end LSV
