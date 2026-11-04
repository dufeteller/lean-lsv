import LSV.TorusBorelCoordinates

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def quotientBorelField (Lx Ly : ℝ) (C : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × UnitAddTorus (Fin 2)) : ℝ :=
  C (w.1,torusRectangleRepresentative Lx Ly w.2)

theorem quotientBorelField_measurable (Lx Ly : ℝ) (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C) :
    Measurable (quotientBorelField Lx Ly C) :=
  hC.comp (measurable_fst.prodMk ((torusRectangleRepresentative_measurable Lx Ly).comp measurable_snd))

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- The rectangular coefficient is recovered almost everywhere under the
ACTUAL occupation base, with no periodicity or boundedness requirement. -/
theorem quotientBorelField_pullback_ae (C : ℝ × (ℝ × ℝ) → ℝ) :
    (fun w => quotientBorelField g.initial.Lx g.initial.Ly C (S.jointTorusPoint w)) =ᵐ[S.occupationBase] C := by
  have hr : ∀ᵐ w ∂S.occupationBase,
      torusRectangleRepresentative g.initial.Lx g.initial.Ly
        (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2)=w.2 :=
    Measure.quasiMeasurePreserving_snd.ae (torusRectangleRepresentative_inverse_ae
      g.initial.Lx g.initial.Ly g.initial.hLx g.initial.hLy)
  filter_upwards [hr] with w hw
  change C (w.1,torusRectangleRepresentative g.initial.Lx g.initial.Ly
    (normalizedTorusPoint g.initial.Lx g.initial.Ly w.2))=C w
  rw [hw]

/-- Exact transfer of any Borel rectangular coefficient/test to the common
law curve. The only spatial modification is on null rectangle boundaries. -/
theorem quotientField_integral_transfer (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C) :
    (∫ w, quotientBorelField g.initial.Lx g.initial.Ly C w ∂S.lawOccupation hg L)=
      ∫ w, L.density w*C w ∂S.occupationBase := by
  rw [S.lawOccupation_integral_transfer hg L _ (quotientBorelField_measurable _ _ C hC)]
  apply integral_congr_ae
  filter_upwards [S.quotientBorelField_pullback_ae C] with w hw
  rw [hw]

theorem quotientField_integrable_iff (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C) :
    Integrable (quotientBorelField g.initial.Lx g.initial.Ly C) (S.lawOccupation hg L) ↔
      Integrable (fun w => L.density w*C w) S.occupationBase := by
  rw [S.lawOccupation_integrable_iff hg L _ (quotientBorelField_measurable _ _ C hC)]
  apply integrable_congr
  filter_upwards [S.quotientBorelField_pullback_ae C] with w hw
  rw [hw]

theorem quotientField_timeLaw_integral (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C)
    (hi : Integrable (fun w => L.density w*C w) S.occupationBase) :
    (∫ t, ∫ z, quotientBorelField g.initial.Lx g.initial.Ly C (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=
      ∫ w, L.density w*C w ∂S.occupationBase := by
  have hli := (S.quotientField_integrable_iff hg L C hC).mpr hi
  have hfub := Measure.integral_compProd hli
  exact hfub.symm.trans (S.quotientField_integral_transfer hg L C hC)
end SelectedFiniteDensitySequence
end
end LSV
