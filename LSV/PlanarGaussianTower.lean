import LSV.PlanarGaussianChain

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Tower formula derived from the actual trajectory construction. -/
theorem planarGaussian_lintegral_next (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ)
    (F : ((i : Finset.Iic n)→ℝ×ℝ)×(ℝ×ℝ)→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻z,F (frestrictLe n z,z (n+1)) ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ→ℝ×ℝ)))=
      ∫⁻z,∫⁻y,F (frestrictLe n z,y) ∂(d n).kernel (z n)
        ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ→ℝ×ℝ)) := by
  have he:=Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _=>ℝ×ℝ) (μ₀:=(μ₀:Measure (ℝ×ℝ))) (κ:=planarGaussianHistoryKernel d) (a:=n)
  change (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)).map (frestrictLe n) ⊗ₘ
    planarGaussianHistoryKernel d n =
    (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)).map
      (fun z=>(frestrictLe n z,z (n+1))) at he
  rw [←lintegral_map hF (by fun_prop),←he,Measure.lintegral_compProd hF]
  rw [lintegral_map (hF.lintegral_kernel_prod_right' (κ:=planarGaussianHistoryKernel d n))
    (measurable_frestrictLe n)]
  rfl

end
end LSV
