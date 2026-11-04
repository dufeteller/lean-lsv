import LSV.OriginalLocalVarianceStability

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Slice-wise dominated convergence gives vanishing local error envelopes
at almost every time. It does not assume time continuity or uniform
convergence of the original coefficient in time. -/
theorem spatialCoefficientError_ae_tendsto
    (C : ℝ) (fn : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (hm : ∀ n,Measurable (fn n)) (hfm : Measurable f)
    (B : ℝ) (hbn : ∀ n z,|fn n z|≤B) (hb : ∀ z,|f z|≤B)
    (ht : ∀ᵐ z ∂volume,Tendsto (fun n => fn n z) atTop (𝓝 (f z))) :
    ∀ᵐ t ∂volume, ∀ L : ℝ,
      Tendsto (fun n => spatialCoefficientError C L fn f n t) atTop (𝓝 0) := by
  rw [Measure.volume_eq_prod ℝ ℝ] at ht
  filter_upwards [Measure.ae_ae_of_ae_prod ht] with t htx
  intro L
  have hn (n : ℕ) : AEStronglyMeasurable (fun x => |fn n (t,x)-f (t,x)|)
      (volume.restrict (Icc (-L-1) (L+1))) := by
    exact (continuous_abs.measurable.comp
      (((hm n).comp (measurable_const.prodMk measurable_id)).sub
        (hfm.comp (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
  have hl := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Icc (-L-1) (L+1)))
    (fun _ => 2*B) (F := fun n x => |fn n (t,x)-f (t,x)|) (f := fun _ => (0:ℝ))
    hn (integrable_const _) (fun n => ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub _ _).trans (by linarith [hbn n (t,x),hb (t,x)])))
    ((htx.filter_mono ae_restrict_le).mono (fun x hx => by
      simpa using (hx.sub_const (f (t,x))).abs))
  have hr := (hl.const_mul C).sqrt
  simpa [spatialCoefficientError] using hr

/-- Concrete spatial error control for the actual local variance sequence,
with convergence at almost every time. The hypotheses are exactly the
value/weak-spatial-derivative data and representatives from H1. -/
theorem originalLocalVarianceApproximation_ae_spatial_error
    (T amin amax K : ℝ) (hmin : 0<amin) (hab : amin≤amax) (hK : 0≤K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t∈Icc 0 T,∀ x,amin≤a (t,x) ∧ a (t,x)≤amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T),Continuous (fun x => a (t,x)))
    (L : ℝ) :
    ∃ e : ℕ → ℝ → ℝ,
      (∀ n,Measurable (e n)) ∧ (∀ n t,0≤e n t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),∀ n x,|x|≤L →
        |originalLocalVarianceApproximation T amin n a (t,x)-a (t,x)|≤e n t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),Tendsto (fun n => e n t) atTop (𝓝 0)) := by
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
    change ‖deriv (fun s => fn n (t,s)) x‖≤C
    rw [Real.norm_eq_abs]
    have hh := hd n t x
    linarith [abs_nonneg (deriv (deriv (fun s => fn n (t,s))) x)]
  have hbounds := local_variance_time_extension_bounds T amin amax hab a ha
  have hm : Measurable f := extendedFactorDiffusion_measurable T amin a ham
  have hfb : ∀ z,|f z|≤amax := fun z => by
    rw [abs_of_pos (hmin.trans_le (hbounds z).1)]
    exact (hbounds z).2
  have hfnb : ∀ n z,|fn n z|≤amax := fun n z => by
    rw [abs_of_pos (hmin.trans_le (hbound n z).1)]
    exact (hbound n z).2
  have hi := factorGrowth_locallyIntegrable f hm
    (bounded_factor_growth f amax (hmin.le.trans hab) hfb)
  have ht : ∀ᵐ z ∂volume,Tendsto (fun n => fn n z) atTop (𝓝 (f z)) :=
    joinedCoefficientApproximation_ae_tendsto f hi amin
  obtain ⟨hme,he,-⟩ := bounded_lipschitz_spatial_error fn f
    (fun n => (hs n).continuous.measurable) hm CL hLip
    (constant_time_extension_spatial_continuity T amin a hc)
    amax (hmin.le.trans hab) hfnb hfb ht T L
  have hlim := spatialCoefficientError_ae_tendsto (4*(CL:ℝ)+4*amax+2) fn f
    (fun n => (hs n).continuous.measurable) hm amax hfnb hfb ht
  refine ⟨spatialCoefficientError (4*(CL:ℝ)+4*amax+2) L fn f,hme,
    fun _ _ => Real.sqrt_nonneg _,?_,?_⟩
  · filter_upwards [he.filter_mono (ae_restrict_le (μ := volume) (s := Icc 0 T)),
      ae_restrict_mem measurableSet_Icc] with t het htt
    intro n x hx
    simpa only [fn,f,extendedFactorDiffusion,ite_eq_left htt] using het n x hx
  · exact (hlim.filter_mono ae_restrict_le).mono (fun t ht => ht L)

end
end LSV
