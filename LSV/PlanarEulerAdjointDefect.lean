import LSV.PlanarEulerAdjointDensity
import LSV.PlanarEulerExteriorInflow

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- A true localized one-step positive-defect bound. The near-field
quantity is the actual adjoint density of the smoothly cut source. The
far-field contribution is estimated from genuine Euler increment moments.
No smallness of the interior adjoint remainder is asserted. -/
theorem eulerStep_cutoff_defect_le_adjoint_error (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (q ν : ProbabilityMeasure (ℝ×ℝ))
    (χ : (ℝ×ℝ)→ℝ) (hχ : Measurable χ) (hχb : ∀x,0≤χ x ∧ χ x≤1)
    (R gap : ℝ) (hgap : 0<gap) (hχone : ∀x,‖x‖<R+gap→χ x=1)
    (g : (ℝ×ℝ)→ℝ) (hg : Measurable g) (hg0 : ∀ᵐy∂volume,0≤g y)
    (hgi : Integrable g volume)
    (hν : (ν : Measure (ℝ×ℝ))=volume.withDensity (fun y=>ENNReal.ofReal (g y))) :
    (((d.eulerStep t h).kernel∘ₘ(q : Measure (ℝ×ℝ))).restrict (Metric.ball 0 R)-ν) univ≤
      ENNReal.ofReal (∫y in Metric.ball 0 R,
        |d.eulerAdjointDensity t h ((q : Measure (ℝ×ℝ)).withDensity
          (fun x=>ENNReal.ofReal (χ x))) y-g y|)+
        ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h/gap^3) := by
  let qnear:=(q : Measure (ℝ×ℝ)).withDensity (fun x=>ENNReal.ofReal (χ x))
  have hnear : qnear≤(q : Measure (ℝ×ℝ)):=by
    calc
      _≤(q : Measure (ℝ×ℝ)).withDensity (fun _=>1):=
        withDensity_mono (ae_of_all _ (fun x=>by
          simpa using ENNReal.ofReal_le_ofReal (hχb x).2))
      _=_:=withDensity_one
  letI : IsFiniteMeasure qnear:=isFiniteMeasure_of_le (q : Measure (ℝ×ℝ)) hnear
  have hu:=d.eulerAdjointDensity_spec t h ε K hh hε hbc hell qnear
  have hb:=kernel_destination_defect_cutoff_L1 (d.eulerStep t h).kernel
    (q : Measure (ℝ×ℝ)) (ν : Measure (ℝ×ℝ)) volume χ hχ hχb
    {x | R+gap≤‖x‖} (measurableSet_le measurable_const continuous_norm.measurable)
    (fun x hx=>hχone x (lt_of_not_ge hx))
    (d.eulerAdjointDensity t h qnear) g hu.1 hg hg0 hu.2.2.2 hν
    (Metric.ball 0 R) Metric.isOpen_ball.measurableSet (hu.2.2.1.sub hgi).integrableOn
  have hfar:=d.eulerStep_exterior_inflow_bound ε K T t h hε hK hh hT hbd hbc hell
    (q : Measure (ℝ×ℝ)) R gap hgap
  simp only [measure_univ,mul_one] at hfar
  exact hb.trans (add_le_add le_rfl hfar)

end PlanarCoefficientField
end
end LSV
