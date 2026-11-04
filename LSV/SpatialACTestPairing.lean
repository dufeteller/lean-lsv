import LSV.TimeTriangleIntegrableFubini
import LSV.NarrowContinuousKernel
import LSV.SpatialCutoffPairingConvergence

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem spatial_probability_time_integral_swap
    (μ : ProbabilityMeasure (ℝ×ℝ)) (g : ℝ × (ℝ×ℝ) → ℝ) (hg : Measurable g)
    (R C : ℝ) (hR : 0≤R) (hb : ∀ r∈Icc 0 R,∀ x,‖g (r,x)‖≤C) :
    (∫ x,(∫ r in 0..R,g (r,x)) ∂(μ:Measure (ℝ×ℝ)))=
      ∫ r in 0..R,∫ x,g (r,x) ∂(μ:Measure (ℝ×ℝ)) := by
  have hi : Integrable g ((volume.restrict (Ioc 0 R)).prod (μ:Measure (ℝ×ℝ))) := by
    apply (integrable_const C).mono' hg.aestronglyMeasurable
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm measurable_const)]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ae_of_all _ (hb r ⟨hr.1.le,hr.2⟩)
  simp_rw [intervalIntegral.integral_of_le hR]
  exact (integral_integral_swap (f:=fun r x=>g (r,x)) hi).symm

theorem spatial_probability_primitive_pairing_add
    (μ : ProbabilityMeasure (ℝ×ℝ)) (g : ℝ × (ℝ×ℝ) → ℝ) (hg : Measurable g)
    (f₀ fR : ℝ×ℝ → ℝ) (hi₀ : Integrable f₀ (μ:Measure (ℝ×ℝ))) (hiR : Integrable fR (μ:Measure (ℝ×ℝ)))
    (R C : ℝ) (hR : 0≤R) (hb : ∀ r∈Icc 0 R,∀ x,‖g (r,x)‖≤C)
    (he : ∀ x,fR x=f₀ x+∫ r in 0..R,g (r,x)) :
    (∫ x,fR x ∂(μ:Measure (ℝ×ℝ)))=(∫ x,f₀ x ∂(μ:Measure (ℝ×ℝ)))+
      ∫ r in 0..R,∫ x,g (r,x) ∂(μ:Measure (ℝ×ℝ)) := by
  have hint : Integrable (fun x=>∫ r in 0..R,g (r,x)) (μ:Measure (ℝ×ℝ)) :=
    (hiR.sub hi₀).congr (ae_of_all _ (fun x=>by
      change fR x-f₀ x=∫ r in 0..R,g (r,x)
      have hh:=he x
      linarith))
  calc
    _ = ∫ x,f₀ x+(∫ r in 0..R,g (r,x)) ∂(μ:Measure (ℝ×ℝ)) := integral_congr_ae (ae_of_all _ he)
    _ = (∫ x,f₀ x ∂(μ:Measure (ℝ×ℝ)))+(∫ x,(∫ r in 0..R,g (r,x)) ∂(μ:Measure (ℝ×ℝ))) := integral_add hi₀ hint
    _ = _ := by rw [spatial_probability_time_integral_swap μ g hg R C hR hb]

/-- The two parameters may enter both the test and the probability law. -/
theorem spatial_parameter_law_pairing_measurable
    (q : ℝ → ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (g : (ℝ × ℝ) × (ℝ×ℝ) → ℝ) (hg : Measurable g) :
    Measurable (fun z : ℝ × ℝ=>∫ x,g (z,x) ∂(q z.2:Measure (ℝ×ℝ))) :=
  (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel (fun z : ℝ × ℝ=>q z.2) (hq.comp continuous_snd))).measurable

/-- Integrating a family of weak spatial identities proves the AC test
pairing. The temporal derivative is merely Borel: no derivative in time of
the coefficient or of the probability law appears. -/
theorem spatial_AC_primitive_pairing
    (q : ℝ → ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (g : ℝ × (ℝ×ℝ) → ℝ) (hg : Measurable g)
    (H : ℝ × ℝ → ℝ) (hH : Measurable H) (R C : ℝ) (hR : 0≤R)
    (hb : ∀ r∈Icc 0 R,∀ x,‖g (r,x)‖≤C)
    (hHi : Integrable H ((volume.restrict (Ioc 0 R)).prod (volume.restrict (Ioc 0 R))))
    (heq : ∀ r∈Icc 0 R,
      (∫ x,g (r,x) ∂(q R:Measure (ℝ×ℝ)))=(∫ x,g (r,x) ∂(q r:Measure (ℝ×ℝ)))+
        ∫ s in r..R,H (r,s)) :
    (∫ x,(∫ r in 0..R,g (r,x)) ∂(q R:Measure (ℝ×ℝ)))=
      (∫ r in 0..R,∫ x,g (r,x) ∂(q r:Measure (ℝ×ℝ)))+
        ∫ s in 0..R,∫ r in 0..s,H (r,s) := by
  let m := fun r=>∫ x,g (r,x) ∂(q R:Measure (ℝ×ℝ))
  let n := fun r=>∫ x,g (r,x) ∂(q r:Measure (ℝ×ℝ))
  have hm : Measurable m := hg.stronglyMeasurable.integral_prod_right'.measurable
  have hn : Measurable n := (hg.stronglyMeasurable.integral_kernel_prod_right'
    (κ:=narrowContinuousKernel q hq)).measurable
  have hmi : IntervalIntegrable m volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    apply (integrable_const C).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa only [m,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=(q R:Measure (ℝ×ℝ))) (ae_of_all _ (hb r ⟨hr.1.le,hr.2⟩))
  have hni : IntervalIntegrable n volume 0 R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    apply (integrable_const C).mono' hn.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simpa only [n,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ:=(q r:Measure (ℝ×ℝ))) (ae_of_all _ (hb r ⟨hr.1.le,hr.2⟩))
  have he : (∫ r in 0..R,m r-n r)=∫ r in 0..R,∫ s in r..R,H (r,s) := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hh := heq r (by simpa only [uIcc_of_le hR] using hr)
    change m r=n r+_ at hh
    linarith
  rw [intervalIntegral.integral_sub hmi hni,time_triangle_fubini_integrable H hH R hR hHi] at he
  rw [spatial_probability_time_integral_swap (q R) g hg R C hR hb]
  change (∫ r in 0..R,m r)=(∫ r in 0..R,n r)+_
  linarith

end
end LSV
