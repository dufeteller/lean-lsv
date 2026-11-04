import LSV.Classical.RectangularFieldTransfer
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The proved occupation identity identifies each integrable Borel
coefficient moment at almost every time. No pointwise joint density of the
law at every time, and no common exceptional set for all Borel fields, is
assumed. This is the timewise form needed for uniform generator estimates. -/
theorem quotientField_timewise_integral (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (C : ℝ × (ℝ × ℝ) → ℝ) (hC : Measurable C)
    (hi : Integrable (fun w => L.density w*C w) S.occupationBase) :
    (fun t => ∫ z, quotientBorelField g.initial.Lx g.initial.Ly C (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))
      =ᵐ[compactTimeMeasure g.T]
    (fun t => ∫ z, L.density (t,z)*C (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) := by
  have hli := (S.quotientField_integrable_iff hg L C hC).mpr hi
  apply Integrable.ae_eq_of_forall_setIntegral_eq _ _
    hli.integral_compProd hi.integral_prod_left
  intro s hs _
  let W : ℝ × (ℝ × ℝ) → ℝ := (Prod.fst ⁻¹' s).indicator C
  have hW : Measurable W := hC.indicator (hs.preimage measurable_fst)
  have hiW : Integrable (fun w => L.density w*W w) S.occupationBase := by
    apply (hi.indicator (hs.preimage measurable_fst)).congr
    exact ae_of_all _ (fun w => by by_cases hw : w.1∈s <;> simp [W,hw])
  have he := S.quotientField_timeLaw_integral hg L W hW hiW
  have hleft : (∫ t, ∫ z, quotientBorelField g.initial.Lx g.initial.Ly W (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T)=
      ∫ t in s, ∫ z, quotientBorelField g.initial.Lx g.initial.Ly C (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∂compactTimeMeasure g.T := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by
      by_cases ht : t∈s <;> simp [W,quotientBorelField,ht])
  have hright : (∫ w, L.density w*W w ∂S.occupationBase)=
      ∫ t in s, ∫ z, L.density (t,z)*C (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly ∂compactTimeMeasure g.T := by
    rw [← integral_indicator hs]
    change (∫ w, L.density w*W w
      ∂(compactTimeMeasure g.T).prod (rectangleMeasure g.initial.Lx g.initial.Ly))=_
    rw [integral_prod _ hiW]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => by by_cases ht : t∈s <;> simp [W,ht])
  exact hleft.symm.trans (he.trans hright)

/-- Probability mass for the same density at almost every time, obtained
from the occupation identity and the actual probability laws. -/
theorem actual_density_mass_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      (∫ z, L.density (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=1 := by
  have hip := (L1.integrable_coeFn L.density).mono_measure S.occupationBase_le
  have he := S.quotientField_timewise_integral hg L (fun _=>1) measurable_const
    (by simpa only [mul_one] using hip)
  filter_upwards [he] with t ht
  simpa [quotientBorelField] using ht.symm

end ClassicalSelectedFiniteDensitySequence
end
end LSV
