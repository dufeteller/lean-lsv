import LSV.PeriodicTentKernel

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Reflection followed by translation preserves integration over one period. -/
theorem periodic_Icc_integral_reflect (L : ℝ) (hL : 0 ≤ L) (F : ℝ → ℝ)
    (hper : Function.Periodic F L) (z : ℝ) :
    (∫ x in Icc 0 L, F (z-x))=(∫ x in Icc 0 L, F x) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL,
    intervalIntegral.integral_comp_sub_left]
  have hh := hper.intervalIntegral_add_eq (z-L) 0
  have he : z-L+L=z := by ring
  rw [zero_add,he] at hh
  rw [sub_zero]
  rw [hh,intervalIntegral.integral_of_le hL,← integral_Icc_eq_integral_Ioc]

/-- The rectangular substitution uses both actual periods of the same integrand. -/
theorem periodic_rectIntegral_reflect (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (F : ℝ × ℝ → ℝ) (hper : PeriodicXY F Lx Ly) (z : ℝ × ℝ) :
    rectIntegral Lx Ly (fun x y => F (z.1-x,z.2-y))=
      rectIntegral Lx Ly (fun x y => F (x,y)) := by
  unfold rectIntegral
  simp_rw [periodic_Icc_integral_reflect Ly hLy (fun y => F (_,y)) (hper.2 _) z.2]
  apply periodic_Icc_integral_reflect Lx hLx (fun x => ∫ y in Icc 0 Ly, F (x,y))
  intro x
  apply integral_congr_ae
  exact ae_of_all _ (fun y => hper.1 y x)

/-- Convolution can be written with the probability density translated instead
of the kernel. This change of variables is proved, not assumed. -/
theorem periodicSpatialConvolution_commuted (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K p : ℝ × ℝ → ℝ) (hK : PeriodicXY K Lx Ly) (hp : PeriodicXY p Lx Ly)
    (z : ℝ × ℝ) :
    periodicSpatialConvolution Lx Ly K p z=
      rectIntegral Lx Ly (fun x y => K (x,y)*p (z-(x,y))) := by
  let F : ℝ × ℝ → ℝ := fun u => K u*p (z-u)
  have hF : PeriodicXY F Lx Ly := by
    constructor
    · intro y x
      dsimp [F]
      have hk : K (x+Lx,y)=K (x,y) := hK.1 y x
      rw [hk]
      have hh := (hp.1 (z.2-y)).sub_eq (z.1-x)
      have he : z.1-(x+Lx)=z.1-x-Lx := by ring
      change K (x,y)*p (z.1-(x+Lx),z.2-y)=K (x,y)*p (z.1-x,z.2-y)
      simpa only [he] using congrArg (fun a => K (x,y)*a) hh
    · intro x y
      dsimp [F]
      have hk : K (x,y+Ly)=K (x,y) := hK.2 x y
      rw [hk]
      have hh := (hp.2 (z.1-x)).sub_eq (z.2-y)
      have he : z.2-(y+Ly)=z.2-y-Ly := by ring
      change K (x,y)*p (z.1-x,z.2-(y+Ly))=K (x,y)*p (z.1-x,z.2-y)
      simpa only [he] using congrArg (fun a => K (x,y)*a) hh
  have hh := periodic_rectIntegral_reflect Lx Ly hLx hLy F hF z
  change rectIntegral Lx Ly (fun x y => p (x,y)*K (z-(x,y)))=_
  rw [← hh]
  congr 1
  funext x y
  change p (x,y)*K (z-(x,y))=K (z-(x,y))*p (z-(z-(x,y)))
  rw [sub_sub_cancel]
  ring
end
end LSV
