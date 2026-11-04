import LSV.ActualFactorLawUniformBudgets
import LSV.Classical.ActualUniformScalarEnvelopeBudgets
import LSV.Classical.FactorEnvelopeScalarMoments

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Uniform moments under the SAME continuous factor law give the four
conditional budgets, with no joint primitive moments or scalar-density moments as inputs. -/
theorem actual_factor_law_uniform_budgets (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β A B : ℝ) (hβ : 1 ≤ β) (hAB : A.HolderConjugate B)
    (U D : ℝ × ℝ → ℝ) (hUm : Measurable U) (hDm : Measurable D)
    (hU0 : ∀ w, 0 ≤ U w) (hD0 : ∀ w, 0 ≤ D w)
    (hVU : ∀ᵐ t ∂activeTimeMeasure g.T, ∀ z, g.timeV (t,z) ≤ U (t,z.2))
    (hVD : ∀ᵐ t ∂activeTimeMeasure g.T, ∀ z, (g.timeV (t,z))⁻¹ ≤ D (t,z.2))
    (hbU : ∀ᵐ t ∂compactTimeMeasure g.T,
      (∫⁻ z, ENNReal.ofReal ((U (t,circleFactorRepresentative g z))^(β*A))
        ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))<⊤)
    (hbD : ∀ᵐ t ∂compactTimeMeasure g.T,
      (∫⁻ z, ENNReal.ofReal ((D (t,circleFactorRepresentative g z))^(β*B))
        ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle))<⊤)
    (δ C : ℝ)
    (hR : ∀ᵐ t ∂activeTimeMeasure g.T, δ ≤ t →
      (∫⁻ z, ENNReal.ofReal ((U (t,circleFactorRepresentative g z))^(β*A))
        ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)).toReal^(1/A)*
      (∫⁻ z, ENNReal.ofReal ((D (t,circleFactorRepresentative g z))^(β*B))
        ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle)).toReal^(1/B) ≤ C) :
    let μ := volume.restrict (Icc 0 g.initial.Lx)
    let ν := volume.restrict (Icc 0 g.initial.Ly)
    ∀ᵐ t ∂activeTimeMeasure g.T, δ ≤ t →
      let P := fun z => L.density (t,z)
      let W := fun z => g.timeV (t,z)
      let Q := fun x => g.q (t,x)
      let M := Calibration.conditionalMoment (ν := ν) P W Q
      let K := fun x => M x*Calibration.conditionalMoment (ν := ν) P (fun z => (W z)⁻¹) Q x-1
      let R := (∫ y, (U (t,y))^(β*A)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/A)*
        (∫ y, (D (t,y))^(β*B)*(∫ x, P (x,y) ∂μ) ∂ν)^(1/B)
      Integrable (fun z => (W z/M z.1)^β*P z) (μ.prod ν) ∧
      Integrable (fun z => ((W z/M z.1)⁻¹)^β*P z) (μ.prod ν) ∧
      (∫ z, (W z/M z.1)^β*P z ∂μ.prod ν) ≤ C ∧
      (∫ z, ((W z/M z.1)⁻¹)^β*P z ∂μ.prod ν) ≤ C ∧
      (∀ᵐ x ∂μ, 0 ≤ K x) ∧
      Integrable (fun x => Q x*(1+K x)^β) μ ∧
      Integrable (fun x => Q x*(K x)^β) μ ∧
      (∫ x, Q x*(1+K x)^β ∂μ) ≤ C ∧
      (∫ x, Q x*(K x)^β ∂μ) ≤ C := by
  have hu := S.factorLaw_finite_scalar_moment_timewise hg L
    (fun w => (U w)^(β*A)) (hUm.pow_const _)
    (fun w => Real.rpow_nonneg (hU0 w) _) hbU
  have hd := S.factorLaw_finite_scalar_moment_timewise hg L
    (fun w => (D w)^(β*B)) (hDm.pow_const _)
    (fun w => Real.rpow_nonneg (hD0 w) _) hbD
  have he : activeTimeMeasure g.T=compactTimeMeasure g.T :=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))
  rw [← he] at hu hd
  apply S.actual_uniform_scalar_envelope_budgets hg L β A B hβ hAB U D
    hUm hDm hU0 hD0 hVU hVD (hu.mono (fun _ h => h.1)) (hd.mono (fun _ h => h.1)) δ C
  filter_upwards [hu,hd,hR] with t hut hdt hrt
  intro hδt
  rw [hut.2,hdt.2]
  exact hrt hδt
end ClassicalSelectedFiniteDensitySequence
end
end LSV
