import LSV.LocalScalarSourceBudget
import LSV.Classical.ActualScalarEnvelopeIntegrability

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- M4 is an INTEGRATED positive-time budget. Localizing the scalar envelope
preserves its exact bound, without imposing integrability near time zero. -/
theorem local_scalar_envelope_joint_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (δ : ℝ) (E : ℝ × ℝ → ℝ)
    (hE : Measurable E) (hE0 : ∀ w, 0 ≤ E w) (B : ℝ) (hB : 0 ≤ B)
    (hb : (∫⁻ t in Icc δ g.T, ∫⁻ z,
      ENNReal.ofReal (E (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) ≤ ENNReal.ofReal B) :
    let W := (Prod.fst ⁻¹' Icc δ g.T).indicator E
    Integrable (fun w => L.density w*W (w.1,w.2.2)) S.occupationBase ∧
      (∫ w, L.density w*W (w.1,w.2.2) ∂S.occupationBase) ≤ B := by
  let W : ℝ × ℝ → ℝ := (Prod.fst ⁻¹' Icc δ g.T).indicator E
  have hW : Measurable W := hE.indicator (measurableSet_Icc.preimage measurable_fst)
  have hW0 : ∀ w, 0 ≤ W w := by
    intro w
    by_cases hw : w.1 ∈ Icc δ g.T <;> simp [W,hw,hE0]
  apply S.scalar_envelope_joint_integral_bound hg L W hW hW0 B hB
  have he : (∫⁻ t, ∫⁻ z, ENNReal.ofReal (W (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T)=
      ∫⁻ t in Icc δ g.T, ∫⁻ z, ENNReal.ofReal (E (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T := by
    rw [← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro t
    by_cases ht : t ∈ Icc δ g.T <;> simp [W,ht]
  exact he.trans_le hb

/-- A nonnegative actual joint source dominated by the scalar envelope
inherits the integrated M4 bound. The actual source moment is a conclusion. -/
theorem local_actual_source_from_scalar_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (δ : ℝ) (E : ℝ × ℝ → ℝ)
    (hE : Measurable E) (hE0 : ∀ w, 0 ≤ E w)
    (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C)
    (hC0 : ∀ᵐ w ∂S.occupationBase, 0 ≤ C w)
    (hCE : ∀ᵐ w ∂S.occupationBase, w.1 ∈ Icc δ g.T → C w ≤ E (w.1,w.2.2))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : (∫⁻ t in Icc δ g.T, ∫⁻ z,
      ENNReal.ofReal (E (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) ≤ ENNReal.ofReal B) :
    let Cδ := (Prod.fst ⁻¹' Icc δ g.T).indicator C
    Integrable (fun w => L.density w*Cδ w) S.occupationBase ∧
      (∫ w, L.density w*Cδ w ∂S.occupationBase) ≤ B := by
  let W : ℝ × ℝ → ℝ := (Prod.fst ⁻¹' Icc δ g.T).indicator E
  let Cδ : ℝ × (ℝ × ℝ) → ℝ := (Prod.fst ⁻¹' Icc δ g.T).indicator C
  have hi := S.local_scalar_envelope_joint_budget hg L δ E hE hE0 B hB hb
  have hp0 := L.nonnegative.filter_mono (ae_mono S.occupationBase_le)
  have hCm : Measurable Cδ := hC.indicator (measurableSet_Icc.preimage measurable_fst)
  have hbound : ∀ᵐ w ∂S.occupationBase,
      |L.density w*Cδ w| ≤ L.density w*W (w.1,w.2.2) := by
    filter_upwards [hp0,hC0,hCE] with w hwp hwc hwe
    by_cases ht : w.1 ∈ Icc δ g.T
    · simp only [Cδ,W,Set.indicator_of_mem,Set.mem_preimage,ht,if_pos] at *
      rw [abs_of_nonneg (mul_nonneg hwp hwc)]
      exact mul_le_mul_of_nonneg_left (hwe ht) hwp
    · simp [Cδ,W,ht]
  have hci : Integrable (fun w => L.density w*Cδ w) S.occupationBase := by
    apply hi.1.mono' ((Lp.stronglyMeasurable L.density).aestronglyMeasurable.mul hCm.aestronglyMeasurable)
    exact hbound
  refine ⟨hci,?_⟩
  exact (integral_mono_ae hci hi.1 (hbound.mono (fun w hw => (le_abs_self _).trans hw))).trans hi.2

/-- The source forcing is a genuine nonnegative L1 function of time. -/
theorem local_actual_source_time_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (δ : ℝ) (E : ℝ × ℝ → ℝ)
    (hE : Measurable E) (hE0 : ∀ w, 0 ≤ E w)
    (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C)
    (hC0 : ∀ᵐ w ∂S.occupationBase, 0 ≤ C w)
    (hCE : ∀ᵐ w ∂S.occupationBase, w.1 ∈ Icc δ g.T → C w ≤ E (w.1,w.2.2))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : (∫⁻ t in Icc δ g.T, ∫⁻ z,
      ENNReal.ofReal (E (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) ≤ ENNReal.ofReal B) :
    let Cδ := (Prod.fst ⁻¹' Icc δ g.T).indicator C
    let H := fun t => ∫ z, L.density (t,z)*Cδ (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly
    Integrable H (compactTimeMeasure g.T) ∧
      (∀ᵐ t ∂compactTimeMeasure g.T, 0 ≤ H t) ∧
      (∫ t, H t ∂compactTimeMeasure g.T) ≤ B := by
  let Cδ := (Prod.fst ⁻¹' Icc δ g.T).indicator C
  have hi := S.local_actual_source_from_scalar_budget hg L δ E hE hE0 C hC hC0 hCE B hB hb
  have hp0 := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  have hc0 := Measure.ae_ae_of_ae_prod hC0
  have hn : ∀ᵐ t ∂compactTimeMeasure g.T,
      0 ≤ ∫ z, L.density (t,z)*Cδ (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
    filter_upwards [hp0,hc0] with t hpt hct
    apply integral_nonneg_of_ae
    filter_upwards [hpt,hct] with z hpz hcz
    by_cases ht : t ∈ Icc δ g.T
    · simpa [Cδ,ht] using mul_nonneg hpz hcz
    · simp [Cδ,ht]
  refine ⟨hi.1.integral_prod_left,hn,?_⟩
  have he := integral_prod (fun w => L.density w*Cδ w) hi.1
  exact he.symm.trans_le hi.2
end ClassicalSelectedFiniteDensitySequence
end
end LSV
