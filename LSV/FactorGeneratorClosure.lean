import LSV.TorusFactorMarginal

open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem partialX_factor_test (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    partialX (fun z : ℝ × ℝ => χ z.2)=(fun _ => 0) := by
  funext z
  have hs := smooth_slice_derivative_x (fun z : ℝ × ℝ => χ z.2) (hχ.comp contDiff_snd) z.1 z.2
  exact hs.unique (hasDerivAt_const z.1 (χ z.2))

theorem partialY_factor_test (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) :
    partialY (fun z : ℝ × ℝ => χ z.2)=(fun z => deriv χ z.2) := by
  funext z
  exact (smooth_slice_derivative_y (fun z : ℝ × ℝ => χ z.2) (hχ.comp contDiff_snd) z.1 z.2).deriv.symm

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def circleFactorRepresentative (g : SmoothPeriodicScalarCurve) (z : UnitAddCircle) : ℝ :=
  g.initial.Ly*(AddCircle.equivIco (1:ℝ) 0 z : ℝ)

def scalarFactorGenerator (g : SmoothPeriodicScalarCurve) (χ : ℝ → ℝ) (w : ℝ × UnitAddCircle) : ℝ :=
  (g.timeEta (w.1,circleFactorRepresentative g w.2))^2*deriv (deriv χ) (circleFactorRepresentative g w.2)/2+
    g.timeDrift (w.1,circleFactorRepresentative g w.2)*deriv χ (circleFactorRepresentative g w.2)

theorem scalarFactorGenerator_measurable (hg : g.SmoothFactorTimeProfile)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) : Measurable (scalarFactorGenerator g χ) := by
  have hr : Measurable (circleFactorRepresentative g) := measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)
  have hc : Measurable (fun w : ℝ × UnitAddCircle => (w.1,circleFactorRepresentative g w.2)) :=
    measurable_fst.prodMk (hr.comp measurable_snd)
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hy : Measurable (fun w : ℝ × UnitAddCircle => circleFactorRepresentative g w.2) := hr.comp measurable_snd
  exact (((hg.eta.continuous.measurable.comp hc).pow_const 2).mul
    (hdd.continuous.measurable.comp hy)).div_const 2 |>.add
      ((hg.drift.continuous.measurable.comp hc).mul (hd.continuous.measurable.comp hy))

/-- Price and mixed derivatives vanish for a factor-only test, so the
ACTUAL nonlinear joint generator closes to the autonomous factor generator. -/
theorem torusGenerator_factor_closure (L : S.StrongDensityLimit)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (w : ℝ × UnitAddTorus (Fin 2)) :
    S.torusGenerator L (fun z => χ z.2) w=scalarFactorGenerator g χ (w.1,w.2 1) := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  unfold torusGenerator quotientBorelField rectangularGenerator
  rw [partialX_factor_test χ hχ,partialY_factor_test χ hχ]
  have hxx : partialX (fun _ : ℝ × ℝ => (0:ℝ))=(fun _ => 0) := by funext z; simp [partialX]
  have hxy : partialY (fun _ : ℝ × ℝ => (0:ℝ))=(fun _ => 0) := by funext z; simp [partialY]
  rw [hxx,hxy,partialY_factor_test (deriv χ) hd]
  simp only [sub_zero,mul_zero,zero_div,zero_add,add_zero]
  rfl
end SelectedFiniteDensitySequence
end
end LSV
