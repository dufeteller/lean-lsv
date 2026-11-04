import LSV.CompactSpatialTestDescent

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Actual smooth periodic lift of a compact test from the centred plane. -/
def compactCenteredTestLift (Lx Ly : ℝ) (φ : ℝ×ℝ→ℝ) : ℝ×ℝ→ℝ :=
  fun z=>compactSpatialPeriodization Lx Ly φ (z-(Lx/2,Ly/2))

theorem compactCenteredTestLift_smooth (Lx Ly R : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (φ : ℝ×ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzx : ∀ z,R≤|z.1|→φ z=0) (hzy : ∀ z,R≤|z.2|→φ z=0) :
    ContDiff ℝ ∞ (compactCenteredTestLift Lx Ly φ) :=
  (compactSpatialPeriodization_smooth Lx Ly R hx hy φ hφ hzx hzy).comp
    (contDiff_id.sub contDiff_const)

theorem compactCenteredTestLift_periodic (Lx Ly : ℝ) (φ : ℝ×ℝ→ℝ) :
    PeriodicXY (compactCenteredTestLift Lx Ly φ) Lx Ly :=
  periodicXY_translate _ _ _ _ (compactSpatialPeriodization_periodic Lx Ly φ)

/-- Equality of all jets used in the weak generator, including at the
cell boundary. The support remains strictly inside the centred cell. -/
theorem compactCenteredTestLift_jets (Lx Ly R : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (hRx : R<Lx/2) (hRy : R<Ly/2) (φ : ℝ×ℝ→ℝ)
    (hzx : ∀ z,R≤|z.1|→φ z=0) (hzy : ∀ z,R≤|z.2|→φ z=0)
    (z : ℝ×ℝ) (hz : z∈Icc 0 Lx ×ˢ Icc 0 Ly) :
    let Q:=compactCenteredTestLift Lx Ly φ
    let w:=z-(Lx/2,Ly/2)
    Q z=φ w ∧ partialX Q z=partialX φ w ∧
      partialX (partialX Q) z=partialX (partialX φ) w ∧
      partialY (partialX Q) z=partialY (partialX φ) w ∧
      partialY (partialY Q) z=partialY (partialY φ) w ∧ partialY Q z=partialY φ w := by
  let w:=z-(Lx/2,Ly/2)
  have hxm : |w.1|≤Lx/2 := by apply abs_le.mpr; constructor <;> dsimp [w] <;> linarith [hz.1.1,hz.1.2]
  have hym : |w.2|≤Ly/2 := by apply abs_le.mpr; constructor <;> dsimp [w] <;> linarith [hz.2.1,hz.2.2]
  have he:=compactSpatialPeriodization_eventuallyEq Lx Ly R hx hy φ hzx hzy w
    (by linarith) (by linarith)
  dsimp only
  rw [show compactCenteredTestLift Lx Ly φ=(fun u=>compactSpatialPeriodization Lx Ly φ (u-(Lx/2,Ly/2))) from rfl]
  simp only [partialX_translate,partialY_translate]
  exact ⟨he.eq_of_nhds,(partialX_eventuallyEq he).eq_of_nhds,
    (partialX_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds,
    (partialY_eventuallyEq (partialX_eventuallyEq he)).eq_of_nhds,
    (partialY_eventuallyEq (partialY_eventuallyEq he)).eq_of_nhds,
    (partialY_eventuallyEq he).eq_of_nhds⟩

theorem compactCenteredTestLift_weights (Lx Ly R : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (hRx : R<Lx/2) (hRy : R<Ly/2) (φ : ℝ×ℝ→ℝ)
    (hzx : ∀ z,R≤|z.1|→φ z=0) (hzy : ∀ z,R≤|z.2|→φ z=0)
    (β : ℝ→ℝ) (t : ℝ) (z : ℝ×ℝ) (hz : z∈Icc 0 Lx ×ˢ Icc 0 Ly)
    (i : Fin 4) :
    generatorTestWeights β (compactCenteredTestLift Lx Ly φ) i (t,z)=
      generatorTestWeights β φ i (t,z-(Lx/2,Ly/2)) := by
  obtain ⟨_,hx',hxx,hxy,hyy,hy'⟩:=compactCenteredTestLift_jets Lx Ly R hx hy hRx hRy φ hzx hzy z hz
  fin_cases i <;> simp [generatorTestWeights,hx',hxx,hxy,hyy,hy']

end
end LSV
