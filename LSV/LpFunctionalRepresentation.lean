import LSV.LpFunctionalDualPower
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Extend

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

/-- On a finite measure space, the representing density and its exact dual
exponent are constructed from the functional. This theorem uses no weak
compactness or preassigned derivative. Representation on bounded measurable
tests is enough for the subsequent distributional derivative construction. -/
theorem lpFunctional_exists_power_density (r s : ℝ) (hrs : r.HolderConjugate s)
    [Fact (1 ≤ ENNReal.ofReal s)]
    (Λ : Lp ℝ (ENNReal.ofReal s) μ →L[ℝ] ℝ) :
    ∃ D : Ω → ℝ, Measurable D ∧ Integrable D μ ∧
      MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z => |D z|^r) μ ∧ (∫ z, |D z|^r ∂μ) ≤ ‖Λ‖^r ∧
      ∀ (f : Ω → ℝ), Measurable f →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C) →
        ∀ hf : MemLp f (ENNReal.ofReal s) μ,
          Λ (hf.toLp f) = ∫ z, D z*f z ∂μ := by
  let m := lpFunctionalSignedMeasure μ (ENNReal.ofReal s) ENNReal.ofReal_ne_top Λ
  let D := m.rnDeriv μ
  have hDm : Measurable D := m.measurable_rnDeriv μ
  have hD : Integrable D μ := m.integrable_rnDeriv μ
  have hset (A : Set Ω) (hA : MeasurableSet A) : (∫ z in A, D z ∂μ) =
      Λ (indicatorConstLp (ENNReal.ofReal s) hA (measure_ne_top μ A) (1:ℝ)) := by
    have h := congrArg (fun v : SignedMeasure Ω => v A)
      (m.withDensityᵥ_rnDeriv_eq μ
        (lpFunctionalSignedMeasure_absolutelyContinuous μ (ENNReal.ofReal s)
          ENNReal.ofReal_ne_top Λ))
    rw [withDensityᵥ_apply hD hA] at h
    exact h.trans (lpFunctionalSignedMeasure_apply μ (ENNReal.ofReal s)
      ENNReal.ofReal_ne_top Λ A hA)
  obtain ⟨hDr, hbound⟩ := lpFunctional_density_power_bound μ r s hrs Λ D hDm hD hset
  have hmem : MemLp D (ENNReal.ofReal r) μ := by
    apply (integrable_norm_rpow_iff hD.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hrs.pos).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hrs.nonneg] using hDr
  refine ⟨D, hDm, hD, hmem, hDr, hbound, ?_⟩
  rintro f hfm ⟨C,hC,hfC⟩ hf
  exact lpFunctional_bounded_representation μ (ENNReal.ofReal s)
    ENNReal.ofReal_ne_top Λ D hD hset f hfm C hC hfC hf

/-- Hahn--Banach is used only on the image of the actual test space. A bound
in the Lq norm automatically kills its null tests. Neither density of the test
space nor an existing weak derivative is assumed. -/
theorem mapped_lp_functional_representation
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (r s : ℝ) (hrs : r.HolderConjugate s) [Fact (1 ≤ ENNReal.ofReal s)]
    (j : T →ₗ[ℝ] Lp ℝ (ENNReal.ofReal s) μ) (l : T →ₗ[ℝ] ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ t, ‖l t‖ ≤ B*‖j t‖) :
    ∃ D : Ω → ℝ, Measurable D ∧ Integrable D μ ∧
      MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z => |D z|^r) μ ∧ (∫ z, |D z|^r ∂μ) ≤ B^r ∧
      ∀ (t : T) (f : Ω → ℝ), Measurable f →
        (∃ C : ℝ, 0 ≤ C ∧ ∀ z, |f z| ≤ C) →
        ∀ hf : MemLp f (ENNReal.ofReal s) μ,
          j t = hf.toLp f → (∫ z, D z*f z ∂μ) = l t := by
  let lr : j.range →L[ℝ] ℝ := l.compLeftInverse j
  have he (t : T) : lr ⟨j t, LinearMap.mem_range_self j t⟩ = l t :=
    l.compLeftInverse_apply_of_bdd j ⟨B,hb⟩ t (j t) rfl
  have hnorm : ‖lr‖ ≤ B := by
    apply lr.opNorm_le_bound hB
    intro u
    obtain ⟨t,ht⟩ := u.property
    have hu : u = ⟨j t, LinearMap.mem_range_self j t⟩ := Subtype.ext ht.symm
    rw [hu,he]
    exact hb t
  obtain ⟨Λ,hΛ,hnormΛ⟩ := exists_extension_norm_eq j.range lr
  obtain ⟨D,hDm,hD,hm,hDr,hbound,hrep⟩ := lpFunctional_exists_power_density μ r s hrs Λ
  refine ⟨D,hDm,hD,hm,hDr,hbound.trans ?_,?_⟩
  · exact Real.rpow_le_rpow (norm_nonneg Λ) (hnormΛ.trans_le hnorm) hrs.nonneg
  · intro t f hfm hfbound hf hj
    rw [←hrep f hfm hfbound hf,←hj]
    exact (hΛ ⟨j t, LinearMap.mem_range_self j t⟩).trans (he t)

end
end LSV
