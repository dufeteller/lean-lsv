import LSV.ScalarPathMarginalCurve

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Time-integrated generators are integrable under any continuous-path
probability law when their coefficients and spatial test are bounded Borel. -/
theorem scalarPathAction_integrable_law
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (g : ℝ → ℝ) (hg : Measurable g)
    (A B : ℝ) (hab : ∀ z,|a z|≤A) (hgb : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ) (ht : 0≤t)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) :
    Integrable (scalarPathAction a g T hT t) (P:Measure C(Icc (0:ℝ) T,ℝ)) := by
  have hm : Measurable (fun p : ℝ × C(Icc (0:ℝ) T,ℝ) =>
      a (p.1,p.2 (scalarTimeClamp T hT p.1))*g (p.2 (scalarTimeClamp T hT p.1))) := by
    apply Measurable.mul
    · exact ha.comp (measurable_fst.prodMk (by fun_prop))
    · exact hg.comp (by fun_prop)
  apply (integrable_const (t*A*B/2)).mono'
    (hm.stronglyMeasurable.integral_prod_left'.const_mul (1/2:ℝ)).aestronglyMeasurable
  exact ae_of_all _ (fun z => scalarPathAction_bound a g A B hab hgb T hT t ht z)

/-- The generator action of a path law is exactly the marginal generator
integrated in time. This is an identity for the same law, not an assumed PDE. -/
theorem scalarPathAction_marginal_pairing
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (g : ℝ → ℝ) (hg : Measurable g)
    (A B : ℝ) (hab : ∀ z,|a z|≤A) (hgb : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (t : ℝ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ)) :
    (∫ z,scalarPathAction a g T hT t z ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))=
      ∫ s in Ioc 0 t,∫ x,a (s,x)/2*g x ∂(scalarPathMarginal T hT P s:Measure ℝ) := by
  have hA : 0≤A := (abs_nonneg (a (0,0))).trans (hab (0,0))
  have hF := scalarPathMarginal_time_pairing T hT P t
    (fun z => a z*g z.2) (ha.mul (hg.comp measurable_snd)) (A*B)
    (fun z => by rw [abs_mul]; exact mul_le_mul (hab z) (hgb z.2) (abs_nonneg _) hA)
  simp only [scalarPathAction,integral_const_mul]
  rw [hF]
  simp_rw [show ∀ s x,a (s,x)/2*g x=(1/2:ℝ)*(a (s,x)*g x) from fun _ _ => by ring,
    integral_const_mul]

/-- A proved path-space generator identity gives the integrated marginal
Fokker--Planck identity. Endpoint and generator integrability are derived. -/
theorem scalarPathMarginal_equation_of_path_identity
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (g : ℝ → ℝ) (hg : Measurable g)
    (A B : ℝ) (hab : ∀ z,|a z|≤A) (hgb : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (C : ℝ) (hφb : ∀ x,|φ x|≤C)
    (heq : (∫ z,φ (z t)-φ (z ⟨0,le_rfl,hT⟩)-scalarPathAction a g T hT t.1 z
      ∂(P:Measure C(Icc (0:ℝ) T,ℝ)))=0) :
    (∫ x,φ x ∂(scalarPathMarginal T hT P t.1:Measure ℝ))=
      (∫ x,φ x ∂(scalarPathMarginal T hT P 0:Measure ℝ))+
        ∫ s in 0..t.1,∫ x,a (s,x)/2*g x ∂(scalarPathMarginal T hT P s:Measure ℝ) := by
  have hi (s : Icc (0:ℝ) T) : Integrable (fun z => φ (z s)) (P:Measure C(Icc (0:ℝ) T,ℝ)) :=
    (integrable_const C).mono'
      (hφ.comp (ContinuousMap.measurable_eval s)).aestronglyMeasurable
      (ae_of_all _ (fun z => hφb (z s)))
  have hact := scalarPathAction_integrable_law a ha g hg A B hab hgb T hT t.1 t.2.1 P
  rw [integral_sub (μ:=(P:Measure C(Icc (0:ℝ) T,ℝ)))
      (f:=fun z => φ (z t)-φ (z ⟨0,le_rfl,hT⟩))
      (g:=scalarPathAction a g T hT t.1) ((hi t).sub (hi ⟨0,le_rfl,hT⟩)) hact,
    integral_sub (μ:=(P:Measure C(Icc (0:ℝ) T,ℝ)))
      (f:=fun z => φ (z t)) (g:=fun z => φ (z ⟨0,le_rfl,hT⟩))
      (hi t) (hi ⟨0,le_rfl,hT⟩)] at heq
  have hcl (s : Icc (0:ℝ) T) : scalarTimeClamp T hT s.1=s :=
    Subtype.ext (scalarTimeClamp_value T hT s.1 s.2)
  rw [scalarPathMarginal_integral T hT P t.1 φ hφ.stronglyMeasurable,
    scalarPathMarginal_integral T hT P 0 φ hφ.stronglyMeasurable,
    hcl t,hcl ⟨0,le_rfl,hT⟩,intervalIntegral.integral_of_le t.2.1]
  rw [scalarPathAction_marginal_pairing a ha g hg A B hab hgb T hT t.1 P] at heq
  linarith


namespace OriginalLSVCoefficientValues

/-- On the actual horizon the constant extension disappears, so the
marginal equation uses the original Borel coefficient a. -/
theorem scalarPathMarginal_original_equation
    (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) (t : Icc (0:ℝ) d.T)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hgb : ∀ x,|g x|≤B)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (C : ℝ) (hφb : ∀ x,|φ x|≤C)
    (heq : (∫ z,φ (z t)-φ (z ⟨0,le_rfl,hT⟩)-
      scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT t.1 z
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))=0) :
    (∫ x,φ x ∂(scalarPathMarginal d.T hT P t.1:Measure ℝ))=
      (∫ x,φ x ∂(scalarPathMarginal d.T hT P 0:Measure ℝ))+
        ∫ s in 0..t.1,∫ x,d.a (s,x)/2*g x ∂(scalarPathMarginal d.T hT P s:Measure ℝ) := by
  have hab (z : ℝ × ℝ) : |extendedFactorDiffusion d.T d.amin d.a z|≤d.amax := by
    have hh := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds z
    rw [abs_of_nonneg (d.amin_pos.le.trans hh.1)]
    exact hh.2
  have he := scalarPathMarginal_equation_of_path_identity
    (extendedFactorDiffusion d.T d.amin d.a)
    (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
    g hg d.amax B hab hgb d.T hT t P φ hφ C hφb heq
  rw [he]
  simp only [intervalIntegral.integral_of_le t.2.1]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT : s∈Icc 0 d.T := ⟨hs.1.le,hs.2.trans t.2.2⟩
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by simp only [extendedFactorDiffusion,ite_eq_left hsT])

end OriginalLSVCoefficientValues

end
end LSV
