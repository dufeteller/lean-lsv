import LSV.TorusOccupationTransfer
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Borel representatives in the ORIGINAL rectangular coordinates. -/
def torusRectangleRepresentative (Lx Ly : ℝ) (z : UnitAddTorus (Fin 2)) : ℝ × ℝ :=
  (Lx*(AddCircle.equivIco (1:ℝ) 0 (z 0) : ℝ),
   Ly*(AddCircle.equivIco (1:ℝ) 0 (z 1) : ℝ))

theorem torusRectangleRepresentative_measurable (Lx Ly : ℝ) :
    Measurable (torusRectangleRepresentative Lx Ly) := by
  have h : Measurable (fun z : UnitAddCircle => (AddCircle.equivIco (1:ℝ) 0 z : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable
  exact (measurable_const.mul (h.comp (measurable_pi_apply 0))).prodMk
    (measurable_const.mul (h.comp (measurable_pi_apply 1)))

theorem torusRectangleRepresentative_normalized (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (z : ℝ × ℝ) (hz : z ∈ Ico 0 Lx ×ˢ Ico 0 Ly) :
    torusRectangleRepresentative Lx Ly (normalizedTorusPoint Lx Ly z)=z := by
  have hx : z.1/Lx ∈ Ico (0:ℝ) (0+1) := by
    constructor
    · exact div_nonneg hz.1.1 hLx.le
    · simpa only [zero_add] using (div_lt_one hLx).mpr hz.1.2
  have hy : z.2/Ly ∈ Ico (0:ℝ) (0+1) := by
    constructor
    · exact div_nonneg hz.2.1 hLy.le
    · simpa only [zero_add] using (div_lt_one hLy).mpr hz.2.2
  have hxe := congrArg (fun u : Ico (0:ℝ) (0+1) => (u : ℝ)) (AddCircle.equivIco_coe_eq hx)
  have hye := congrArg (fun u : Ico (0:ℝ) (0+1) => (u : ℝ)) (AddCircle.equivIco_coe_eq hy)
  apply Prod.ext
  · change Lx*(AddCircle.equivIco (1:ℝ) 0 ((z.1/Lx : ℝ) : UnitAddCircle) : ℝ)=z.1
    rw [hxe]
    exact mul_div_cancel₀ z.1 (ne_of_gt hLx)
  · change Ly*(AddCircle.equivIco (1:ℝ) 0 ((z.2/Ly : ℝ) : UnitAddCircle) : ℝ)=z.2
    rw [hye]
    exact mul_div_cancel₀ z.2 (ne_of_gt hLy)

theorem rectangleMeasure_ae_Ico (Lx Ly : ℝ) :
    ∀ᵐ z ∂rectangleMeasure Lx Ly, z ∈ Ico 0 Lx ×ˢ Ico 0 Ly := by
  have hx : ∀ᵐ x : ℝ ∂volume.restrict (Icc 0 Lx), x ∈ Ico 0 Lx := by
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ico
  have hy : ∀ᵐ y : ℝ ∂volume.restrict (Icc 0 Ly), y ∈ Ico 0 Ly := by
    rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ)))]
    exact ae_restrict_mem measurableSet_Ico
  exact (Measure.quasiMeasurePreserving_fst.ae hx).and (Measure.quasiMeasurePreserving_snd.ae hy)

theorem torusRectangleRepresentative_inverse_ae (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    (fun z => torusRectangleRepresentative Lx Ly (normalizedTorusPoint Lx Ly z)) =ᵐ[rectangleMeasure Lx Ly]
      (fun z => z) :=
  (rectangleMeasure_ae_Ico Lx Ly).mono (fun z hz => torusRectangleRepresentative_normalized Lx Ly hLx hLy z hz)
end
end LSV
