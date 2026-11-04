import LSV.ScalarUniformLimitProperties
import LSV.ScalarCircleTestDensity

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The continuous candidate represents the previously constructed law
against each smooth periodic test, at every time, including both endpoints. -/
theorem uniformScalarLimit_smooth_moment (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (P : ScalarPeriodicKernel d.L) (p : C(UnitAddCircle,ℝ))
    (hp : ∀ z, p z=P.value (d.L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)))
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ x in Icc 0 d.L, d.extendScalarCylinder f (t,x)*P.value x)=
      ∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle) := by
  let K := fun m => scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
    (scalarSmoothingRadius_pos d.hL (σ m))
  obtain ⟨B,hB⟩ := P.lipschitz d.hL
  obtain ⟨C,hC,hCP⟩ := P.bounded d.hL
  have hu := d.compactSmoothedJet_slice_uniform_limit 0 σ f hlim t ht
  have h₁ : Tendsto (fun m => ∫ x in Icc 0 d.L, d.smoothedDensity (K m) t x*P.value x)
      atTop (𝓝 (∫ x in Icc 0 d.L, d.extendScalarCylinder f (t,x)*P.value x)) := by
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall (fun m =>
        ((d.smoothedDensity_smooth_space (K m) t).continuous.mul
          P.smooth.continuous).aestronglyMeasurable)
    · refine ⟨d.densityJetPointBudget 0*C,Eventually.of_forall (fun m => ?_)⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      apply mul_le_mul _ (hCP x) (abs_nonneg _) (d.densityJetPointBudget_nonnegative 0)
      exact d.compact_smoothed_jet_point_bound 0 _
        (scalarSmoothingRadius_pos d.hL (σ m)) (scalarSmoothingRadius_small d.hL (σ m)) t x ht hx
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact (hu.tendsto_at hx).mul_const (P.value x)
  have h₂ : Tendsto (fun m => ∫ x in Icc 0 d.L, d.smoothedDensity (K m) t x*P.value x)
      atTop (𝓝 (∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun m => by
        simpa only [Real.norm_eq_abs,mul_comm,smoothedDensity,K] using
          P.compact_average_test_error d.hL B hB _ (scalarSmoothingRadius_pos d.hL (σ m))
            (scalarSmoothingRadius_small d.hL (σ m)) (d.weakLaw t) p hp)
    simpa only [Function.comp_def,mul_comm,mul_zero] using (tendsto_const_nhds (x := (B:ℝ))).mul
      ((scalarSmoothingRadius_tendsto d.L).comp hσ.tendsto_atTop)
  exact tendsto_nhds_unique h₁ h₂

/-- Extension to ALL continuous circle tests. No uncountable intersection
of almost-everywhere identities is used: this identity holds at each time. -/
theorem uniformScalarLimit_law_moment (d : SmoothPeriodicScalarInput)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (f : ScalarClosedCylinder d.T d.L →ᵇ ℝ)
    (hlim : TendstoUniformly (fun m z => d.compactSmoothedJet 0 (σ m) z) f atTop)
    (h : C(UnitAddCircle,ℝ)) (t : ℝ) (ht : t∈Icc 0 d.T) :
    (∫ x in Icc 0 d.L, d.extendScalarCylinder f (t,x)*h ((x/d.L : ℝ) : UnitAddCircle))=
      ∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle) := by
  let q : ℝ → ℝ := fun x => d.extendScalarCylinder f (t,x)
  have hq : Continuous q := (d.extendScalarCylinder_continuous f).comp
    (continuous_const.prodMk continuous_id)
  have hq0 (x : ℝ) (hx : x∈Icc 0 d.L) : 0≤q x := by
    rw [show q x=f (⟨t,ht⟩,⟨x,hx⟩) from d.extendScalarCylinder_eq f t x ht hx]
    exact d.uniformScalarLimit_nonnegative σ f hlim _
  have hm : (∫ x in Icc 0 d.L, q x)=1 := d.uniformScalarLimit_mass σ f hlim t ht
  have hc (g : C(UnitAddCircle,ℝ)) : Continuous (fun x : ℝ => g ((x/d.L : ℝ) : UnitAddCircle)) :=
    g.continuous.comp (continuous_quotient_mk'.comp (continuous_id.div_const d.L))
  have hi (g : C(UnitAddCircle,ℝ)) : Integrable g (d.weakLaw t : Measure UnitAddCircle) :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨P,p,hrep,hcoe,happrox⟩ := scalar_circle_smooth_dense d.L d.hL h (ε/2) (half_pos hε)
  have he := d.uniformScalarLimit_smooth_moment σ hσ f hlim P p hrep t ht
  have hleft : |(∫ x in Icc 0 d.L, q x*h ((x/d.L : ℝ) : UnitAddCircle))-
      (∫ x in Icc 0 d.L, q x*p ((x/d.L : ℝ) : UnitAddCircle))|≤ε/2 := by
    have i₁ : Integrable (fun x => q x*h ((x/d.L : ℝ) : UnitAddCircle))
        (volume.restrict (Icc 0 d.L)) := (hq.mul (hc h)).integrableOn_Icc
    have i₂ : Integrable (fun x => q x*p ((x/d.L : ℝ) : UnitAddCircle))
        (volume.restrict (Icc 0 d.L)) := (hq.mul (hc p)).integrableOn_Icc
    rw [← integral_sub i₁ i₂]
    have hnorm := norm_integral_le_integral_norm
      (μ := volume.restrict (Icc 0 d.L))
      (fun x => q x*h ((x/d.L : ℝ) : UnitAddCircle)-q x*p ((x/d.L : ℝ) : UnitAddCircle))
    have i₃ : Integrable (fun x => q x*(ε/2)) (volume.restrict (Icc 0 d.L)) :=
      (hq.mul_const (ε/2)).integrableOn_Icc
    have hb := integral_mono_ae (i₁.sub i₂).norm i₃
      ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => by
        simp only [Pi.sub_apply]
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hq0 x hx),abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (happrox _).le (hq0 x hx)))
    rw [integral_mul_const,hm,one_mul] at hb
    exact hnorm.trans hb
  have hright : |(∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle))-
      (∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle))|≤ε/2 := by
    rw [← integral_sub (hi p) (hi h),← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (d.weakLaw t : Measure UnitAddCircle))
      (f := fun z => p z-h z) (C := ε/2)
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using (happrox z).le))
  have hmid : (∫ x in Icc 0 d.L, q x*p ((x/d.L : ℝ) : UnitAddCircle))=
      ∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle) := by
    simp_rw [hcoe]
    exact he
  rw [hmid] at hleft
  change |(∫ x in Icc 0 d.L, q x*h ((x/d.L : ℝ) : UnitAddCircle))-
    (∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle))|≤ε
  have htri := abs_add_le
    ((∫ x in Icc 0 d.L, q x*h ((x/d.L : ℝ) : UnitAddCircle))-
      (∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle)))
    ((∫ z, p z ∂(d.weakLaw t : Measure UnitAddCircle))-
      (∫ z, h z ∂(d.weakLaw t : Measure UnitAddCircle)))
  rw [sub_add_sub_cancel] at htri
  linarith

end SmoothPeriodicScalarInput
end
end LSV
