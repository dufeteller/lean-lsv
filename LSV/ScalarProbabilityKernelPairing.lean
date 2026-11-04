import LSV.ScalarACTestPairing

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A uniform terminal L1 budget yields actual product integrability against
an arbitrary probability law, without assuming that law has a density. -/
theorem scalar_probability_kernel_integrable
    (μ : ProbabilityMeasure ℝ) (H : ℝ × ℝ → ℝ) (hH : Measurable H)
    (C : ℝ) (hI : ∀ x,Integrable (fun y=>H (x,y)))
    (hb : ∀ x,(∫ y,|H (x,y)|)≤C) :
    Integrable H ((μ:Measure ℝ).prod volume) := by
  apply (integrable_prod_iff hH.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ hI,?_⟩
  apply (integrable_const C).mono'
    hH.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  exact ae_of_all _ (fun x=>by
    rw [Real.norm_of_nonneg (integral_nonneg (fun y=>norm_nonneg _))]
    exact hb x)

/-- Integration against a probability measure preserves the terminal L1
budget. In particular all subsequent Fubini exchanges are legitimate. -/
theorem scalar_probability_kernel_marginal_L1
    (μ : ProbabilityMeasure ℝ) (H : ℝ × ℝ → ℝ) (hH : Measurable H)
    (C : ℝ) (hI : ∀ x,Integrable (fun y=>H (x,y)))
    (hb : ∀ x,(∫ y,|H (x,y)|)≤C) :
    Integrable (fun y=>∫ x,H (x,y) ∂(μ:Measure ℝ)) ∧
    (∫ y,|∫ x,H (x,y) ∂(μ:Measure ℝ)|)≤C := by
  have hi := scalar_probability_kernel_integrable μ H hH C hI hb
  refine ⟨hi.integral_prod_right,?_⟩
  calc
    _ ≤ ∫ y,∫ x,‖H (x,y)‖ ∂(μ:Measure ℝ) :=
      integral_mono_ae hi.integral_prod_right.norm hi.integral_norm_prod_right
        (ae_of_all _ (fun y=>norm_integral_le_integral_norm (fun x=>H (x,y))))
    _ = ∫ x,(∫ y,‖H (x,y)‖) ∂(μ:Measure ℝ) :=
      (integral_integral_swap (f:=fun x y=>‖H (x,y)‖) hi.norm).symm
    _ ≤ ∫ x,C ∂(μ:Measure ℝ) := integral_mono_ae hi.integral_norm_prod_left
      (integrable_const C) (ae_of_all _ hb)
    _ = C := by simp

/-- Multiplication by a bounded Borel test preserves the proved product
integrability and permits exchanging the source and terminal integrals. -/
theorem scalar_probability_kernel_bounded_pairing
    (μ : ProbabilityMeasure ℝ) (H : ℝ × ℝ → ℝ) (hH : Measurable H)
    (C : ℝ) (hI : ∀ x,Integrable (fun y=>H (x,y)))
    (hb : ∀ x,(∫ y,|H (x,y)|)≤C)
    (f : ℝ → ℝ) (hf : Measurable f) (B : ℝ) (hfb : ∀ y,|f y|≤B) :
    (∫ y,f y*(∫ x,H (x,y) ∂(μ:Measure ℝ)))=
      ∫ x,(∫ y,f y*H (x,y)) ∂(μ:Measure ℝ) := by
  have hi := scalar_probability_kernel_integrable μ H hH C hI hb
  have hiF : Integrable (fun z : ℝ × ℝ=>f z.2*H z) ((μ:Measure ℝ).prod volume) :=
    hi.bdd_mul (hf.comp measurable_snd).aestronglyMeasurable
      (ae_of_all _ (fun z=>hfb z.2))
  simp_rw [← integral_const_mul]
  exact (integral_integral_swap hiF).symm

end
end LSV
