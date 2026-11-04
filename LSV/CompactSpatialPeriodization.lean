import LSV.CoordinatePeriodization
import LSV.Classical.ActualGeneratorMomentBound

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def compactSpatialPeriodization (Lx Ly : ℝ) (φ : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  coordinatePeriodization Ly (0,1) (coordinatePeriodization Lx (1,0) φ)

theorem compactSpatialPeriodization_smooth (Lx Ly R : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzx : ∀ z, R≤|z.1| → φ z=0) (hzy : ∀ z, R≤|z.2| → φ z=0) :
    ContDiff ℝ ∞ (compactSpatialPeriodization Lx Ly φ) := by
  have hX := coordinatePeriodization_smooth Lx R hx
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) (by rfl) φ hφ hzx
  exact coordinatePeriodization_smooth Ly R hy (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (0,1) (by rfl) _ hX (coordinatePeriodization_preserves_zero Lx R
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (1,0) (by rfl) φ hzy)

theorem compactSpatialPeriodization_periodic (Lx Ly : ℝ) (φ : ℝ × ℝ → ℝ) :
    PeriodicXY (compactSpatialPeriodization Lx Ly φ) Lx Ly := by
  constructor
  · intro y x
    have h := coordinatePeriodization_preserves_translate Ly (0,1) (Lx • (1,0))
      (coordinatePeriodization Lx (1,0) φ) (coordinatePeriodization_translate Lx (1,0) φ) (x,y)
    simpa only [compactSpatialPeriodization,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,
      Prod.mk_add_mk,add_zero] using h
  · intro x y
    have h := coordinatePeriodization_translate Ly (0,1)
      (coordinatePeriodization Lx (1,0) φ) (x,y)
    simpa only [compactSpatialPeriodization,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,
      Prod.mk_add_mk,add_zero] using h

/-- Exact local equality, including neighbourhoods of the seams of the
centred cell. The support stays strictly inside the cell. -/
theorem compactSpatialPeriodization_eventuallyEq (Lx Ly R : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (φ : ℝ × ℝ → ℝ)
    (hzx : ∀ z, R≤|z.1| → φ z=0) (hzy : ∀ z, R≤|z.2| → φ z=0)
    (z : ℝ × ℝ) (hxm : |z.1|+R<Lx) (hym : |z.2|+R<Ly) :
    compactSpatialPeriodization Lx Ly φ =ᶠ[𝓝 z] φ := by
  have hX := coordinatePeriodization_eventuallyEq Lx R hx
    (ContinuousLinearMap.fst ℝ ℝ ℝ) (1,0) (by rfl) φ hzx z hxm
  have hY := coordinatePeriodization_eventuallyEq Ly R hy
    (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) (by rfl) _
    (coordinatePeriodization_preserves_zero Lx R (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1,0) (by rfl) φ hzy) z hym
  exact hY.trans hX

theorem partialX_eventuallyEq {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : f =ᶠ[𝓝 z] g) : partialX f =ᶠ[𝓝 z] partialX g := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with w hw
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0)) hw

theorem partialY_eventuallyEq {f g : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (h : f =ᶠ[𝓝 z] g) : partialY f =ᶠ[𝓝 z] partialY g := by
  filter_upwards [h.fderiv (𝕜:=ℝ)] with w hw
  exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (0,1)) hw

theorem periodicXY_bound_from_centered (Lx Ly : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (f : ℝ × ℝ → ℝ) (hp : PeriodicXY f Lx Ly) (M : ℝ)
    (hb : ∀ z, |z.1|≤Lx/2 → |z.2|≤Ly/2 → |f z|≤M) : ∀ z, |f z|≤M := by
  intro z
  obtain ⟨x,hx',_,heX⟩ := periodic_value_centered (Lx/2) (by positivity)
    (fun x => f (x,z.2)) (by convert hp.1 z.2 using 1 <;> ring) z.1
  obtain ⟨y,hy',_,heY⟩ := periodic_value_centered (Ly/2) (by positivity)
    (fun y => f (x,y)) (by convert hp.2 x using 1 <;> ring) z.2
  change |f (z.1,z.2)|≤M
  rw [heX,heY]
  exact hb (x,y) hx' hy'

/-- All derivatives used by the generator keep the SAME bound after
periodization. There is no torus-dependent derivative loss. -/
theorem compactSpatialPeriodization_test_bound (Lx Ly R M : ℝ) (hx : 0<Lx) (hy : 0<Ly)
    (hRx : R<Lx/2) (hRy : R<Ly/2)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hzx : ∀ z, R≤|z.1| → φ z=0) (hzy : ∀ z, R≤|z.2| → φ z=0)
    (hb : LSVGeneratorTestBound φ M) :
    LSVGeneratorTestBound (compactSpatialPeriodization Lx Ly φ) M := by
  let P := compactSpatialPeriodization Lx Ly φ
  have hP := compactSpatialPeriodization_smooth Lx Ly R hx hy φ hφ hzx hzy
  have hp := compactSpatialPeriodization_periodic Lx Ly φ
  have hl (z : ℝ × ℝ) (hxz : |z.1|≤Lx/2) (hyz : |z.2|≤Ly/2) : P =ᶠ[𝓝 z] φ :=
    compactSpatialPeriodization_eventuallyEq Lx Ly R hx hy φ hzx hzy z (by linarith) (by linarith)
  have hdx := periodicXY_partialX P Lx Ly hP hp
  have hdy := periodicXY_partialY P Lx Ly hP hp
  have bx := periodicXY_bound_from_centered Lx Ly hx hy (partialX P) hdx M
    (fun z hz hz' => by rw [(partialX_eventuallyEq (hl z hz hz')).eq_of_nhds]; exact (hb z).1)
  have bxx := periodicXY_bound_from_centered Lx Ly hx hy (partialX (partialX P))
    (periodicXY_partialX _ _ _ (smooth_partialX P hP) hdx) M
    (fun z hz hz' => by
      rw [(partialX_eventuallyEq (partialX_eventuallyEq (hl z hz hz'))).eq_of_nhds]
      exact (hb z).2.1)
  have bxy := periodicXY_bound_from_centered Lx Ly hx hy (partialY (partialX P))
    (periodicXY_partialY _ _ _ (smooth_partialX P hP) hdx) M
    (fun z hz hz' => by
      rw [(partialY_eventuallyEq (partialX_eventuallyEq (hl z hz hz'))).eq_of_nhds]
      exact (hb z).2.2.1)
  have byy := periodicXY_bound_from_centered Lx Ly hx hy (partialY (partialY P))
    (periodicXY_partialY _ _ _ (smooth_partialY P hP) hdy) M
    (fun z hz hz' => by
      rw [(partialY_eventuallyEq (partialY_eventuallyEq (hl z hz hz'))).eq_of_nhds]
      exact (hb z).2.2.2.1)
  have by' := periodicXY_bound_from_centered Lx Ly hx hy (partialY P) hdy M
    (fun z hz hz' => by rw [(partialY_eventuallyEq (hl z hz hz')).eq_of_nhds]; exact (hb z).2.2.2.2)
  exact fun z => ⟨bx z,bxx z,bxy z,byy z,by' z⟩

end
end LSV
