import LSV.TimeTriangleIntegrableFubini

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fubini and the pointwise primitive identify an integral-valued temporal
primitive. Integrability of the entire time-space rate is sufficient. -/
theorem integrable_time_primitive (g : ℝ×(ℝ×ℝ)→ℝ)
    (f₀ fR : ℝ×ℝ→ℝ) (hi₀ : Integrable f₀ volume)
    (R : ℝ) (hR : 0≤R)
    (hgi : Integrable g ((volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))))
    (he : ∀ x,fR x=f₀ x+∫ r in 0..R,g (r,x)) :
    (∫ x,fR x)=(∫ x,f₀ x)+∫ r in 0..R,∫ x,g (r,x) := by
  have hiInt : Integrable (fun x=>∫ r in 0..R,g (r,x)) volume:=by
    simpa only [intervalIntegral.integral_of_le hR] using hgi.integral_prod_right
  calc
    _=∫ x,f₀ x+(∫ r in 0..R,g (r,x)):=integral_congr_ae (ae_of_all _ he)
    _=(∫ x,f₀ x)+(∫ x,∫ r in 0..R,g (r,x)):=integral_add hi₀ hiInt
    _=_:=by
      simp_rw [intervalIntegral.integral_of_le hR]
      congr 1
      exact (integral_integral_swap (f:=fun r x=>g (r,x)) hgi).symm

/-- Integrating a bounded temporal rate against an arbitrary signed L¹
weight. This is the version needed for unbounded drift/covariance fluxes. -/
theorem integrable_weighted_time_primitive
    (F : ℝ×ℝ→ℝ) (hF : Integrable F volume)
    (g : ℝ×(ℝ×ℝ)→ℝ) (hg : Measurable g)
    (f₀ fR : ℝ×ℝ→ℝ) (hi₀ : Integrable (fun x=>f₀ x*F x) volume)
    (hiR : Integrable (fun x=>fR x*F x) volume)
    (R B : ℝ) (hR : 0≤R) (hb : ∀ r∈Icc 0 R,∀ x,‖g (r,x)‖≤B)
    (he : ∀ x,fR x=f₀ x+∫ r in 0..R,g (r,x)) :
    (∫ x,fR x*F x)=(∫ x,f₀ x*F x)+∫ r in 0..R,∫ x,g (r,x)*F x := by
  let μ:=(volume.restrict (Ioc 0 R)).prod (volume : Measure (ℝ×ℝ))
  have hiBase : Integrable (fun w : ℝ×(ℝ×ℝ)=>F w.2) μ:=by
    simpa only [one_mul] using (integrable_const (1:ℝ) : Integrable (fun _ : ℝ=>(1:ℝ))
      (volume.restrict (Ioc 0 R))).mul_prod hF
  have hi : Integrable (fun w : ℝ×(ℝ×ℝ)=>g w*F w.2) μ:=by
    apply hiBase.bdd_mul hg.aestronglyMeasurable
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with w hw
    exact hb w.1 ⟨hw.1.le,hw.2⟩ w.2
  have hprim : ∀ x,fR x*F x=f₀ x*F x+∫ r in 0..R,g (r,x)*F x:=by
    intro x
    rw [intervalIntegral.integral_mul_const,he x]
    ring
  have hiInt : Integrable (fun x=>∫ r in 0..R,g (r,x)*F x) volume:=by
    simpa only [intervalIntegral.integral_of_le hR] using hi.integral_prod_right
  calc
    _=∫ x,(f₀ x*F x)+(∫ r in 0..R,g (r,x)*F x):=integral_congr_ae (ae_of_all _ hprim)
    _=(∫ x,f₀ x*F x)+(∫ x,∫ r in 0..R,g (r,x)*F x):=integral_add hi₀ hiInt
    _=_:=by
      simp_rw [intervalIntegral.integral_of_le hR]
      congr 1
      exact (integral_integral_swap (f:=fun r x=>g (r,x)*F x) hi).symm

end
end LSV
