import LSV.TorusBorelCoordinates
import LSV.DensityMapIdentification

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarCellRepresentative (L : ℝ) (z : UnitAddCircle) : ℝ :=
  L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)

theorem scalarCellRepresentative_measurable (L : ℝ) : Measurable (scalarCellRepresentative L) :=
  measurable_const.mul (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)

theorem scalarCellRepresentative_inverse (L : ℝ) (hL : 0<L) (x : ℝ) (hx : x∈Ico 0 L) :
    scalarCellRepresentative L ((x/L : ℝ) : UnitAddCircle)=x := by
  have h : x/L∈Ico (0:ℝ) (0+1) :=
    ⟨div_nonneg hx.1 hL.le,by simpa only [zero_add] using (div_lt_one hL).mpr hx.2⟩
  have he := congrArg (fun u : Ico (0:ℝ) (0+1) => (u:ℝ)) (AddCircle.equivIco_coe_eq h)
  unfold scalarCellRepresentative
  rw [he,mul_div_cancel₀ _ hL.ne']

theorem scalarCellRepresentative_inverse_ae (L : ℝ) (hL : 0<L) :
    (fun x : ℝ => scalarCellRepresentative L ((x/L : ℝ) : UnitAddCircle))
      =ᵐ[volume.restrict (Icc 0 L)] id := by
  rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  exact (ae_restrict_mem measurableSet_Ico).mono (fun x hx => scalarCellRepresentative_inverse L hL x hx)

end
end LSV
