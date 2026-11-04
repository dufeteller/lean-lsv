import LSV.LpZeroExtension
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Restriction of an indicator by the isometric zero extension is the
indicator of the intersection, as an actual equality in Lq. -/
theorem lpZeroExtension_indicator (A : Set Ω) (hA : MeasurableSet A)
    (B : Set Ω) (hB : MeasurableSet B) (hAB : μ (B∩A)≠∞) :
    lpZeroExtension μ q A hA
      (indicatorConstLp q hB (by simpa only [Measure.restrict_apply hB] using hAB) (1:ℝ)) =
    indicatorConstLp q (hB.inter hA) hAB (1:ℝ) := by
  apply Lp.ext
  let f := indicatorConstLp (μ:=μ.restrict A) q hB
    (by simpa only [Measure.restrict_apply hB] using hAB) (1:ℝ)
  have hf : ∀ᵐ z ∂μ,z∈A→f z=B.indicator (fun _=> (1:ℝ)) z :=
    (ae_restrict_iff' hA).mp (indicatorConstLp_coeFn (p:=q) (μ:=μ.restrict A)
      (hs:=hB) (hμs:=by simpa only [Measure.restrict_apply hB] using hAB) (c:=(1:ℝ)))
  filter_upwards [lpZeroExtension_coeFn μ q A hA f,hf,
    indicatorConstLp_coeFn (p:=q) (μ:=μ) (hs:=hB.inter hA) (hμs:=hAB) (c:=(1:ℝ))]
    with z h1 h2 h3
  rw [h1,h3]
  by_cases ha:z∈A
  · rw [indicator_of_mem ha,h2 ha]
    by_cases hb:z∈B <;> simp [hb,ha]
  · simp [ha]

/-- Local density representatives of one global functional agree on nested
regions. No uniqueness of a PDE or weak derivative is used. -/
theorem lpFunctional_local_densities_compatible
    (Λ : Lp ℝ q μ →L[ℝ] ℝ)
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : A⊆B) (hfinA : μ A<∞) (hfinB : μ B<∞)
    (D E : Ω→ℝ) (hD : Integrable D (μ.restrict A)) (hE : Integrable E (μ.restrict B))
    (hDset : ∀ (U : Set Ω) (hU : MeasurableSet U),
      (∫ z in U,D z ∂μ.restrict A)=
      lpFunctionalRestriction μ q A hA Λ
        (indicatorConstLp q hU (by
          exact (lt_of_le_of_lt (measure_mono (subset_univ U))
            (by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hfinA)).ne) (1:ℝ)))
    (hEset : ∀ (U : Set Ω) (hU : MeasurableSet U),
      (∫ z in U,E z ∂μ.restrict B)=
      lpFunctionalRestriction μ q B hB Λ
        (indicatorConstLp q hU (by
          exact (lt_of_le_of_lt (measure_mono (subset_univ U))
            (by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hfinB)).ne) (1:ℝ))) :
    D =ᵐ[μ.restrict A] E := by
  have hEA : Integrable E (μ.restrict A) := hE.mono_measure (Measure.restrict_mono hAB le_rfl)
  apply Integrable.ae_eq_of_forall_setIntegral_eq D E hD hEA
  intro U hU hUfin
  have hUA : μ (U∩A)≠∞ := (lt_of_le_of_lt (measure_mono inter_subset_right) hfinA).ne
  have he : (U∩A)∩B=U∩A := inter_eq_left.mpr (inter_subset_right.trans hAB)
  calc
    (∫ z in U,D z ∂μ.restrict A) = Λ (indicatorConstLp q (hU.inter hA) hUA (1:ℝ)) := by
      rw [hDset U hU]
      change Λ (lpZeroExtension μ q A hA _) = _
      rw [lpZeroExtension_indicator μ q A hA U hU hUA]
    _ = ∫ z in U∩A,E z ∂μ.restrict B := by
      rw [hEset (U∩A) (hU.inter hA)]
      change _ = Λ (lpZeroExtension μ q B hB _)
      rw [lpZeroExtension_indicator μ q B hB (U∩A) (hU.inter hA) (by simpa only [he] using hUA)]
      congr 1
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p:=q) (μ:=μ)
        (hs:=hU.inter hA) (hμs:=hUA) (c:=(1:ℝ)),
        indicatorConstLp_coeFn (p:=q) (μ:=μ)
        (hs:=(hU.inter hA).inter hB) (hμs:=by simpa only [he] using hUA) (c:=(1:ℝ))]
        with z h1 h2
      simp only [h1,h2,he]
    _ = ∫ z in U,E z ∂μ.restrict A := by
      rw [Measure.restrict_restrict (hU.inter hA),Measure.restrict_restrict hU,he]

end
end LSV
