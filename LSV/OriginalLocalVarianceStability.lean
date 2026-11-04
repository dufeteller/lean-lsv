import LSV.IntegratedSpatialCoefficientError

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Continuity of spatial representatives is preserved by constant time
extension, even though the extension may jump at the time endpoints. -/
theorem constant_time_extension_spatial_continuity (T c : ℝ) (f : ℝ × ℝ → ℝ)
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x => f (t,x))) :
    ∀ᵐ t ∂volume, Continuous (fun x => extendedFactorDiffusion T c f (t,x)) := by
  have hh := (ae_restrict_iff' measurableSet_Icc).mp hc
  filter_upwards [hh] with t ht
  by_cases htime : t ∈ Icc 0 T
  · simpa only [extendedFactorDiffusion,ite_eq_left htime] using ht htime
  · simpa only [extendedFactorDiffusion,ite_eq_right htime] using
      (continuous_const : Continuous (fun _ : ℝ => c))

/-- The concrete local variances admit a deterministic, measurable spatial
error envelope with a vanishing L2 time norm. The original continuous spatial
representatives are used, as prescribed in H1. Neither a scalar solution nor
any estimate for that solution is assumed here. -/
theorem originalLocalVarianceApproximation_stability_error
    (T amin amax K : ℝ) (hmin : 0 < amin) (hab : amin ≤ amax) (hK : 0 ≤ K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |D z|+|DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T), Continuous (fun x => a (t,x)))
    (L : ℝ) :
    ∃ e : ℕ → ℝ → ℝ,
      (∀ n, Measurable (e n)) ∧ (∀ n t, 0 ≤ e n t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ n x, |x| ≤ L →
        |originalLocalVarianceApproximation T amin n a (t,x)-a (t,x)| ≤ e n t) ∧
      Tendsto (fun n => ∫ t in Icc 0 T, e n t ^ 2) atTop (𝓝 0) := by
  let f := extendedFactorDiffusion T amin a
  let fn := fun n => originalLocalVarianceApproximation T amin n a
  obtain ⟨hs,-,hbound,⟨C,hC,hd⟩,-⟩ := originalLocalVarianceApproximation_properties
    T amin amax K hmin hab hK a D DD ham hDm hDDm ha hb hsec
  let CL : ℝ≥0 := ⟨C,hC⟩
  have hLip (n : ℕ) (t : ℝ) : LipschitzWith CL (fun x => fn n (t,x)) := by
    apply lipschitzWith_of_nnnorm_deriv_le
      (((hs n).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
    intro x
    apply NNReal.coe_le_coe.mp
    change ‖deriv (fun s => fn n (t,s)) x‖ ≤ C
    rw [Real.norm_eq_abs]
    have hh := hd n t x
    linarith [abs_nonneg (deriv (deriv (fun s => fn n (t,s))) x)]
  have hbounds := local_variance_time_extension_bounds T amin amax hab a ha
  have hm : Measurable f := extendedFactorDiffusion_measurable T amin a ham
  have hfbound : ∀ z, |f z| ≤ amax := fun z => by
    rw [abs_of_pos (hmin.trans_le (hbounds z).1)]
    exact (hbounds z).2
  have hfbn : ∀ n z, |fn n z| ≤ amax := fun n z => by
    rw [abs_of_pos (hmin.trans_le (hbound n z).1)]
    exact (hbound n z).2
  have hi := factorGrowth_locallyIntegrable f hm
    (bounded_factor_growth f amax (hmin.le.trans hab) hfbound)
  have ht : ∀ᵐ z ∂volume, Tendsto (fun n => fn n z) atTop (𝓝 (f z)) :=
    joinedCoefficientApproximation_ae_tendsto f hi amin
  obtain ⟨hme,he,hl⟩ := bounded_lipschitz_spatial_error fn f
    (fun n => (hs n).continuous.measurable) hm CL hLip
    (constant_time_extension_spatial_continuity T amin a hc)
    amax (hmin.le.trans hab) hfbn hfbound ht T L
  refine ⟨spatialCoefficientError (4*(CL:ℝ)+4*amax+2) L fn f,hme,
    fun _ _ => Real.sqrt_nonneg _,?_,hl⟩
  filter_upwards [he.filter_mono (ae_restrict_le (μ:=volume) (s:=Icc 0 T)),
    ae_restrict_mem measurableSet_Icc] with t het htt
  intro n x hx
  simpa only [fn,f,extendedFactorDiffusion,ite_eq_left htt] using het n x hx

end
end LSV
