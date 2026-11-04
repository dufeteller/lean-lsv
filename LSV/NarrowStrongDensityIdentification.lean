import LSV.MarginalConvergence
import LSV.SpatialSmoothTestSeparation

open MeasureTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A narrow limit and an L1 density limit describe the same measure. -/
theorem narrow_limit_density_of_L1
    (q : ℕ→ProbabilityMeasure (ℝ×ℝ)) (μ : ProbabilityMeasure (ℝ×ℝ))
    (f : ℕ→(ℝ×ℝ)→ℝ) (p : (ℝ×ℝ)→ℝ)
    (hf : ∀ n,Integrable (f n) volume) (hp : Integrable p volume)
    (hf0 : ∀ n,∀ᵐ x ∂volume,0≤f n x) (hp0 : ∀ᵐ x ∂volume,0≤p x)
    (hrep : ∀ n,(q n : Measure (ℝ×ℝ))=volume.withDensity (fun x=>ENNReal.ofReal (f n x)))
    (hn : Tendsto q atTop (𝓝 μ))
    (hL1 : Tendsto (fun n=>∫ x,|f n x-p x| ∂volume) atTop (𝓝 0)) :
    (μ : Measure (ℝ×ℝ))=volume.withDensity (fun x=>ENNReal.ofReal (p x)) := by
  letI := isFiniteMeasure_withDensity_ofReal hp.hasFiniteIntegral
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro h
  have hprod (n) : Integrable (fun x=>(f n x-p x)*h x) volume:=
    ((hf n).sub hp).mul_bdd h.continuous.aestronglyMeasurable
      (ae_of_all _ (fun x=>h.norm_coe_le_norm x))
  have hb (n) : |(∫ x,h x ∂(q n : Measure (ℝ×ℝ)))-(∫ x,p x*h x ∂volume)|≤
      ‖h‖*(∫ x,|f n x-p x| ∂volume) := by
    rw [hrep n,integral_withDensity_ofReal _ _ (hf n).aemeasurable (hf0 n),
      ←integral_sub ((hf n).mul_bdd h.continuous.aestronglyMeasurable
        (ae_of_all _ (fun x=>h.norm_coe_le_norm x)))
        (hp.mul_bdd h.continuous.aestronglyMeasurable
          (ae_of_all _ (fun x=>h.norm_coe_le_norm x)))]
    simp_rw [←sub_mul]
    calc
      |∫ x,(f n x-p x)*h x ∂volume|≤∫ x,|(f n x-p x)*h x| ∂volume:=
        by simpa only [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun x=>(f n x-p x)*h x))
      _≤∫ x,‖h‖*|f n x-p x| ∂volume:=integral_mono_ae (hprod n).abs
        (((hf n).sub hp).abs.const_mul _) (ae_of_all _ (fun x=>by
          dsimp only
          rw [abs_mul,mul_comm]
          exact mul_le_mul_of_nonneg_right (h.norm_coe_le_norm x) (abs_nonneg _)))
      _=‖h‖*(∫ x,|f n x-p x| ∂volume):=integral_const_mul _ _
  have ht : Tendsto (fun n=>(∫ x,h x ∂(q n : Measure (ℝ×ℝ)))-(∫ x,p x*h x ∂volume)) atTop (𝓝 0):=
    squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using hb n)
      (by simpa using hL1.const_mul ‖h‖)
  have he : (∫ x,h x ∂(μ : Measure (ℝ×ℝ)))-(∫ x,p x*h x ∂volume)=0:=
    tendsto_nhds_unique (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hn) h).sub_const _) ht
  rw [integral_withDensity_ofReal _ _ hp.aemeasurable hp0]
  exact sub_eq_zero.mp he

/-- Space-time strong convergence and all-time narrow convergence identify
the same density on a common a.e. set of time slices. The internal further
extraction only proves this identity; the original narrow limit is unchanged. -/
theorem density_slices_of_narrow_and_spaceTime_L1
    {X : Type*} [MeasurableSpace X] (κ : Measure X) [SFinite κ]
    (q : ℕ→X→ProbabilityMeasure (ℝ×ℝ)) (μ : X→ProbabilityMeasure (ℝ×ℝ))
    (f : ℕ→X×(ℝ×ℝ)→ℝ) (p : X×(ℝ×ℝ)→ℝ)
    (hf : ∀ n,Integrable (f n) (κ.prod volume)) (hp : Integrable p (κ.prod volume))
    (hf0 : ∀ n,∀ᵐ w ∂κ.prod volume,0≤f n w) (hp0 : ∀ᵐ w ∂κ.prod volume,0≤p w)
    (hrep : ∀ n,∀ᵐ t ∂κ,(q n t : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (f n (t,z))))
    (hn : ∀ᵐ t ∂κ,Tendsto (fun n=>q n t) atTop (𝓝 (μ t)))
    (hL1 : Tendsto (fun n=>∫ w,|f n w-p w| ∂κ.prod volume) atTop (𝓝 0)) :
    ∀ᵐ t ∂κ,(μ t : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (p (t,z))) := by
  let e : ℕ→X→ℝ:=fun n t=>∫ z,|f n (t,z)-p (t,z)| ∂volume
  have hei (n) : Integrable (e n) κ:=((hf n).sub hp).abs.integral_prod_left
  have he : Tendsto (fun n=>∫ t,|e n t-(0:ℝ)| ∂κ) atTop (𝓝 0):=by
    have heq (n) : (∫ t,|e n t-(0:ℝ)| ∂κ)=(∫ w,|f n w-p w| ∂κ.prod volume):=by
      simp only [sub_zero,e,abs_of_nonneg (integral_nonneg (fun _=>abs_nonneg _))]
      exact (integral_prod (fun w=>|f n w-p w|) ((hf n).sub hp).abs).symm
    simpa only [heq] using hL1
  obtain ⟨σ,hσ,hae⟩:=exists_subsequence_ae_of_L1 e (fun _=>0) hei (integrable_zero _ _ _) he
  have hfi := ae_all_iff.mpr (fun n=>(hf n).prod_right_ae)
  have hfn := ae_all_iff.mpr (fun n=>Measure.ae_ae_of_ae_prod (hf0 n))
  have hfr := ae_all_iff.mpr hrep
  filter_upwards [hae,hfi,hfn,hfr,hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hn]
    with t ht hft hnt hrt hpt hpnt hqt
  exact narrow_limit_density_of_L1 (fun n=>q (σ n) t) (μ t)
    (fun n z=>f (σ n) (t,z)) (fun z=>p (t,z))
    (fun n=>hft (σ n)) hpt (fun n=>hnt (σ n)) hpnt
    (fun n=>hrt (σ n)) (hqt.comp hσ.tendsto_atTop) ht

end
end LSV
