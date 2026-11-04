import LSV.ScalarCoefficientStability

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The primitive spatial Lipschitz bound and ellipticity supply the two
Lipschitz constants needed for a scalar SDE construction. -/
theorem scalar_drift_diffusion_lipschitz (a : ℝ → ℝ) (amin : ℝ) (K : ℝ≥0)
    (hm : 0<amin) (ha : ∀ x, amin≤a x) (hLip : LipschitzWith K a) :
    LipschitzWith (K/2) (fun x => -a x/2) ∧
    LipschitzWith (K/⟨2*Real.sqrt amin,by positivity⟩) (fun x => Real.sqrt (a x)) := by
  have hsm : 0<Real.sqrt amin := Real.sqrt_pos.mpr hm
  constructor
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have hh := hLip.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at hh
    change |-a x/2- -a y/2|≤((K:ℝ)/2)*|x-y|
    have heq : -a x/2- -a y/2=-(a x-a y)/2 := by ring
    rw [heq,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    change |Real.sqrt (a x)-Real.sqrt (a y)|≤((K:ℝ)/(2*Real.sqrt amin))*|x-y|
    have hh := hLip.dist_le_mul x y
    rw [Real.dist_eq,Real.dist_eq] at hh
    apply (elliptic_sqrt_difference_bound (a x) (a y) amin hm (ha x) (ha y)).trans
    have hd := div_le_div_of_nonneg_right hh (show 0≤2*Real.sqrt amin by positivity)
    simpa only [div_mul_eq_mul_div] using hd

/-- Spatial Lipschitz representatives follow from the original weak
spatial derivatives. Time is still only measurable. The limiting coefficient
is identified on one null set of times, not on a position-dependent null set. -/
theorem original_scalar_spatial_lipschitz
    (T amin amax K : ℝ) (hmin : 0<amin) (hab : amin≤amax) (hK : 0≤K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t∈Icc 0 T, ∀ x, amin≤a (t,x) ∧ a (t,x)≤amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 T}, |D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x => a (t,x))) :
    ∃ C : ℝ≥0,
      (∀ n t, LipschitzWith C (fun x => originalLocalVarianceApproximation T amin n a (t,x))) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T),
        LipschitzWith C (fun x => a (t,x)) ∧
        LipschitzWith (C/2) (fun x => -a (t,x)/2) ∧
        LipschitzWith (C/⟨2*Real.sqrt amin,by positivity⟩) (fun x => Real.sqrt (a (t,x))) := by
  obtain ⟨hs,-,-,⟨C,hC,hder⟩,-⟩ := originalLocalVarianceApproximation_properties
    T amin amax K hmin hab hK a D DD ham hDm hDDm ha hb hsec
  let CL : ℝ≥0 := ⟨C,hC⟩
  have hLip (n : ℕ) (t : ℝ) : LipschitzWith CL
      (fun x => originalLocalVarianceApproximation T amin n a (t,x)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (((hs n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s)) x‖≤C
    rw [Real.norm_eq_abs]
    have hd := hder n t x
    linarith [abs_nonneg (deriv (deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s))) x)]
  let f := extendedFactorDiffusion T amin a
  have hbound := local_variance_time_extension_bounds T amin amax hab a ha
  have hm : Measurable f := extendedFactorDiffusion_measurable T amin a ham
  have hi : LocallyIntegrable f volume := factorGrowth_locallyIntegrable f hm
    (bounded_factor_growth f amax (hmin.le.trans hab) (fun z => by
      rw [abs_of_pos (hmin.trans_le (hbound z).1)]
      exact (hbound z).2))
  have ht : ∀ᵐ z ∂volume,
      Tendsto (fun n => originalLocalVarianceApproximation T amin n a z) atTop (𝓝 (f z)) :=
    joinedCoefficientApproximation_ae_tendsto f hi amin
  rw [Measure.volume_eq_prod ℝ ℝ] at ht
  have htt := (Measure.ae_ae_of_ae_prod ht).filter_mono
    (ae_restrict_le (μ:=volume) (s:=Icc 0 T))
  refine ⟨CL,hLip,?_⟩
  filter_upwards [hc,htt,ae_restrict_mem measurableSet_Icc] with t hct hts htime
  have hts' : ∀ᵐ x ∂volume,
      Tendsto (fun n => originalLocalVarianceApproximation T amin n a (t,x)) atTop (𝓝 (a (t,x))) := by
    simpa only [f,extendedFactorDiffusion,ite_eq_left htime] using hts
  obtain ⟨-,hl⟩ := lipschitz_ae_tendsto_everywhere
    (fun n x => originalLocalVarianceApproximation T amin n a (t,x)) (fun x => a (t,x))
    CL (fun n => hLip n t) hct hts'
  exact ⟨hl,scalar_drift_diffusion_lipschitz (fun x => a (t,x)) amin CL hmin
    (fun x => (ha t htime x).1) hl⟩

end
end LSV
