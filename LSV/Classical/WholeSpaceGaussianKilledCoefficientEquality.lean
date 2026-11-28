import LSV.Classical.WholeSpaceGaussianOccupationContraction
import LSV.PlanarKilledOccupationSupport
import LSV.Classical.WholeSpaceGaussianDiffusionResidual

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Localization agrees with the averaged covariance on the actual killed
occupation. This equality can be composed with square roots and clipping,
unlike an equality of covariance primitives alone. -/
theorem localizedGaussianCovariance_killed_ae
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (n : ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (t : Icc (0:ℝ) d.T) (i : Fin 3) :
    (C.localizedGaussianField H ε (4*n+3)).covariance i =ᵐ[
      planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t]
      C.timeGaussianCovariance ε i := by
  filter_upwards [planarKilledOccupation_time_mem d.T hT.le P (2*((n:ℝ)+1)) t,
    planarKilledOccupation_spatial_lt d.T hT.le P (2*((n:ℝ)+1)) t] with w ht hz
  have hs : w.1∈Icc 0 d.T := ⟨ht.1.le,ht.2.trans t.2.2⟩
  have hball : w.2∈Metric.closedBall (0:ℝ×ℝ) (((4*n+3:ℕ):ℝ)+1) := by
    rw [Metric.mem_closedBall,dist_zero_right]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  exact (C.localizedGaussianField_eq_on_closedBall ε (4*n+3) w.1 hs w.2 hball).1 i

/-- The actual localized diagonal diffusions have the same residual budget
as the averaged coefficients. This is an occupation estimate for the exact
coefficients used by the localized SDE, including the heat correction. -/
theorem localizedGaussian_diffusion_residual_occupation
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hd : ∀s:Icc (0:ℝ) d.T, planarKilledLaw d.T P (2*((n:ℝ)+1)) s ≤
      (C.timeGaussianLaw ε s.1 : Measure (ℝ×ℝ)))
    (t : Icc (0:ℝ) d.T) (i : Fin 2) (K : ℝ) (hK : 0≤K) :
    let k : Fin 3 := if i=0 then 0 else 2
    let j : Fin 4 := if i=0 then 0 else 2
    let a := (C.localizedGaussianField H ε (4*n+3)).covariance k
    let E := fun w => (Real.sqrt (a w)-Real.sqrt (clip K (a w-ε)+ε))^2
    Integrable E (planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t) ∧
      (∫w, E w ∂planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t) ≤
        ∫w, |C.generatorCoefficientVector j w-clip K (C.generatorCoefficientVector j w)|
          ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous) := by
  let k : Fin 3 := if i=0 then 0 else 2
  let j : Fin 4 := if i=0 then 0 else 2
  have hcov : C.timeGaussianCovariance ε k =
      (fun w => C.timeGaussianCoefficient ε (C.generatorCoefficientVector j) w+ε) := by
    fin_cases i <;> rfl
  obtain ⟨hi,hbudget⟩ := C.timeGaussianKilledOccupation_diffusion_residual ε hε P
    (2*((n:ℝ)+1)) hd t (C.generatorCoefficientVector j)
    (C.generatorCoefficientVector_measurable H j)
    (C.generatorCoefficientVector_integrable_occupation H j) K hK ε
  have he : (fun w => (Real.sqrt ((C.localizedGaussianField H ε (4*n+3)).covariance k w)-
      Real.sqrt (clip K ((C.localizedGaussianField H ε (4*n+3)).covariance k w-ε)+ε))^2) =ᵐ[
        planarKilledOccupation d.T hT.le P (2*((n:ℝ)+1)) t]
      (fun w => (Real.sqrt (C.timeGaussianCoefficient ε (C.generatorCoefficientVector j) w+ε)-
        Real.sqrt (clip K (C.timeGaussianCoefficient ε (C.generatorCoefficientVector j) w)+ε))^2) := by
    filter_upwards [C.localizedGaussianCovariance_killed_ae H ε n P t k] with w hw
    rw [hw,hcov]
    simp only [add_sub_cancel_right]
  exact ⟨hi.congr he.symm,(integral_congr_ae he).trans_le hbudget⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
