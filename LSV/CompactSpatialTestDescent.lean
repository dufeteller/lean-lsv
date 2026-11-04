import LSV.CompactSpatialPeriodization
import LSV.TorusFactorMarginal
import LSV.Classical.CenteredLawIdentification

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem partialX_translate (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) :
    partialX (fun z => f (z-c))=fun z => partialX f (z-c) := by
  funext z
  simp only [partialX,fderiv_comp_sub]

theorem partialY_translate (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) :
    partialY (fun z => f (z-c))=fun z => partialY f (z-c) := by
  funext z
  simp only [partialY,fderiv_comp_sub]

theorem generatorTestBound_translate (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) (M : ℝ)
    (hf : LSVGeneratorTestBound f M) : LSVGeneratorTestBound (fun z => f (z-c)) M := by
  intro z
  simp only [partialX_translate,partialY_translate]
  exact hf (z-c)

theorem periodicXY_translate (f : ℝ × ℝ → ℝ) (c : ℝ × ℝ) (Lx Ly : ℝ)
    (hf : PeriodicXY f Lx Ly) : PeriodicXY (fun z => f (z-c)) Lx Ly := by
  constructor
  · intro y x
    change f (x+Lx-c.1,y-c.2)=f (x-c.1,y-c.2)
    rw [show x+Lx-c.1=(x-c.1)+Lx by ring]
    exact hf.1 (y-c.2) (x-c.1)
  · intro x y
    change f (x-c.1,y+Ly-c.2)=f (x-c.1,y-c.2)
    rw [show y+Ly-c.2=(y-c.2)+Ly by ring]
    exact hf.2 (x-c.1) (y-c.2)

/-- A compact test on the centred plane has a genuine smooth torus test
with identical derivative bounds. The equality holds at every quotient
point, including seams, because the test vanishes near the cell boundary. -/
theorem compact_spatial_test_descends (Lx Ly R M : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (hRx : R<Lx/2) (hRy : R<Ly/2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzx : ∀ z, R≤|z.1| → φ z=0) (hzy : ∀ z, R≤|z.2| → φ z=0)
    (hb : LSVGeneratorTestBound φ M) :
    ∃ h : C(UnitAddTorus (Fin 2),ℝ),
      ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint Lx Ly z)) ∧
      LSVGeneratorTestBound (fun z => h (normalizedTorusPoint Lx Ly z)) M ∧
      ∀ z, h z=φ (centeredTorusRepresentative Lx Ly z) := by
  let P := compactSpatialPeriodization Lx Ly φ
  let c : ℝ × ℝ := (Lx/2,Ly/2)
  let Q := fun z => P (z-c)
  have hP := compactSpatialPeriodization_smooth Lx Ly R hx hy φ hφ hzx hzy
  have hQ : ContDiff ℝ ∞ Q := hP.comp (contDiff_id.sub contDiff_const)
  have hpQ := periodicXY_translate P c Lx Ly (compactSpatialPeriodization_periodic Lx Ly φ)
  obtain ⟨h,hh⟩ := periodic_test_descends Lx Ly hx hy Q hQ.continuous hpQ
  have he : (fun z => h (normalizedTorusPoint Lx Ly z))=Q := funext hh
  refine ⟨h,by rw [he]; exact hQ,?_,?_⟩
  · rw [he]
    exact generatorTestBound_translate P c M
      (compactSpatialPeriodization_test_bound Lx Ly R M hx hy hRx hRy φ hφ hzx hzy hb)
  · intro z
    let w := torusRectangleRepresentative Lx Ly z
    have hwx : 0≤w.1 ∧ w.1≤Lx := by
      have hi := (AddCircle.equivIco (1:ℝ) 0 (z 0)).property
      simp only [zero_add] at hi
      exact ⟨mul_nonneg hx.le hi.1,by simpa only [w,torusRectangleRepresentative,mul_one]
        using mul_le_mul_of_nonneg_left hi.2.le hx.le⟩
    have hwy : 0≤w.2 ∧ w.2≤Ly := by
      have hi := (AddCircle.equivIco (1:ℝ) 0 (z 1)).property
      simp only [zero_add] at hi
      exact ⟨mul_nonneg hy.le hi.1,by simpa only [w,torusRectangleRepresentative,mul_one]
        using mul_le_mul_of_nonneg_left hi.2.le hy.le⟩
    have hxw : |(w-c).1|≤Lx/2 := by
      apply abs_le.mpr
      change - (Lx/2)≤w.1-Lx/2 ∧ w.1-Lx/2≤Lx/2
      constructor <;> linarith
    have hyw : |(w-c).2|≤Ly/2 := by
      apply abs_le.mpr
      change - (Ly/2)≤w.2-Ly/2 ∧ w.2-Ly/2≤Ly/2
      constructor <;> linarith
    have hlocal := compactSpatialPeriodization_eventuallyEq Lx Ly R hx hy φ hzx hzy
      (w-c) (by linarith) (by linarith)
    have heval := hh w
    rw [normalizedTorusPoint_representative Lx Ly hx hy] at heval
    exact heval.trans hlocal.eq_of_nhds

end
end LSV
