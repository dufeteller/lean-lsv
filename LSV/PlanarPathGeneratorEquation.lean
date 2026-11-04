import LSV.PlanarPathMarginalCurve

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The true generator martingale yields the forward equation for the
actual time marginals. The time integral is justified by Fubini using the
common almost-everywhere-in-time bound; no density or initial moment occurs. -/
theorem pathMarginal_generator_equation
    (c : PlanarCoefficientField) (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (A : ℝ) (hA : ∀z,|φ z|≤A) (K : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c.generator φ (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hM : Martingale (c.pathGeneratorCompensated φ T hT)
      (planarNaturalPathFiltration T) (P:Measure _)) (t : Icc (0:ℝ) T) :
    (∫z,φ z ∂(planarPathMarginal T hT P t:Measure (ℝ×ℝ)))=
      (∫z,φ z ∂(planarPathMarginal T hT P 0:Measure (ℝ×ℝ)))+
      ∫s in Ioc (0:ℝ) t.1,∫z,c.generator φ (s,z) ∂(planarPathMarginal T hT P s:Measure (ℝ×ℝ)) := by
  let t₀ : Icc (0:ℝ) T:=⟨0,⟨le_rfl,hT⟩⟩
  have hi (u : Icc (0:ℝ) T) : Integrable (fun f:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (f u)) (P:Measure _):=
    (integrable_const A).mono' (hφ.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (fun f=>hA _))
  have hp : Integrable (fun f=>planarPathCoefficientIntegral (c.generator φ) T hT t f)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
    convert ((hi t).sub (hi t₀)).sub (hM.integrable t) using 1
    ext f
    simp only [Pi.sub_apply,pathGeneratorCompensated,t₀]
    ring
  have hz:=hM.setIntegral_eq (i:=t₀) (j:=t) (show t₀≤t from t.2.1) MeasurableSet.univ
  simp only [setIntegral_univ,t₀,pathGeneratorCompensated_zero,integral_zero] at hz
  change 0=∫f,φ (f t)-φ (f t₀)-
    planarPathCoefficientIntegral (c.generator φ) T hT t f ∂(P:Measure _) at hz
  have hid : Integrable (fun f:C(Icc (0:ℝ) T,ℝ×ℝ)=>φ (f t)-φ (f t₀)) (P:Measure _):=(hi t).sub (hi t₀)
  rw [integral_sub hid hp,integral_sub (hi t) (hi t₀)] at hz
  have htime:=planarPathMarginal_time_pairing T hT P t (c.generator φ)
    (c.generator_measurable φ hφ) K hb
  change (∫f,planarPathCoefficientIntegral (c.generator φ) T hT t f ∂(P:Measure _))=_ at htime
  simp_rw [planarPathMarginal_integral T hT P _ φ hφ.continuous.stronglyMeasurable]
  have htclamp:scalarTimeClamp T hT t.1=t:=Subtype.ext (scalarTimeClamp_value T hT t.1 t.2)
  have h0clamp:scalarTimeClamp T hT 0=t₀:=Subtype.ext (scalarTimeClamp_value T hT 0 ⟨le_rfl,hT⟩)
  rw [htclamp,h0clamp]
  linarith

end PlanarCoefficientField
end
end LSV
