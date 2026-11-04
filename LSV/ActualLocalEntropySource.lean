import LSV.LocalScalarSourceBudget

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The actual k-square source plus a nonnegative scalar remainder inherits
its local integrated envelope budget. The remainder may be d^2, or the E2
alternative |eta_y|^2+(b_y)_-, without requiring a d^2 budget in E2. -/
theorem local_actual_entropy_source_budget (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (δ : ℝ) (Kstar R : ℝ × ℝ → ℝ)
    (hK : Measurable Kstar) (hR : Measurable R)
    (hK0 : ∀ w, 0 ≤ Kstar w) (hR0 : ∀ w, 0 ≤ R w)
    (hk : ∀ᵐ w ∂S.occupationBase, w.1 ∈ Icc δ g.T → |g.timeK w| ≤ Kstar (w.1,w.2.2))
    (B : ℝ) (hB : 0 ≤ B)
    (hb : (∫⁻ t in Icc δ g.T, ∫⁻ z,
      ENNReal.ofReal ((Kstar (t,circleFactorRepresentative g z))^2+
        R (t,circleFactorRepresentative g z))
      ∂(S.torusFactorLaw hg L t : Measure UnitAddCircle) ∂compactTimeMeasure g.T) ≤ ENNReal.ofReal B) :
    let C := fun w : ℝ × (ℝ × ℝ) => (g.timeK w)^2+R (w.1,w.2.2)
    let Cδ := (Prod.fst ⁻¹' Icc δ g.T).indicator C
    Integrable (fun w => L.density w*Cδ w) S.occupationBase ∧
      (∫ w, L.density w*Cδ w ∂S.occupationBase) ≤ B := by
  let E := fun w : ℝ × ℝ => (Kstar w)^2+R w
  let C := fun w : ℝ × (ℝ × ℝ) => (g.timeK w)^2+R (w.1,w.2.2)
  have hEm : Measurable E := (hK.pow_const (2:ℕ)).add hR
  have hCm : Measurable C :=
    (((g.smooth_timeK hg).continuous.pow 2).measurable).add
      (hR.comp (measurable_fst.prodMk measurable_snd.snd))
  have hC0 : ∀ᵐ w ∂S.occupationBase, 0 ≤ C w :=
    ae_of_all _ (fun w => add_nonneg (sq_nonneg _) (hR0 _))
  have hCE : ∀ᵐ w ∂S.occupationBase, w.1 ∈ Icc δ g.T → C w ≤ E (w.1,w.2.2) := by
    filter_upwards [hk] with w hw
    intro ht
    have hs : (g.timeK w)^2 ≤ (Kstar (w.1,w.2.2))^2 := by
      have hh := (sq_le_sq₀ (abs_nonneg (g.timeK w)) (hK0 (w.1,w.2.2))).mpr (hw ht)
      simpa only [sq_abs] using hh
    change (g.timeK w)^2+R (w.1,w.2.2) ≤ (Kstar (w.1,w.2.2))^2+R (w.1,w.2.2)
    linarith
  exact S.local_actual_source_from_scalar_budget hg L δ E hEm
    (fun w => add_nonneg (sq_nonneg _) (hR0 _)) C hCm hC0 hCE B hB hb
end SelectedFiniteDensitySequence
end
end LSV
