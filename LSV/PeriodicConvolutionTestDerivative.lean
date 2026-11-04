import LSV.RectangleParameterDerivative

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Differentiation falls on the SMOOTH TEST, not on the continuous kernel.
This is applicable to the actual triangular approximate identity. -/
theorem coordinateX_periodicSpatialConvolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) (z : ℝ × ℝ) :
    deriv (fun s => periodicSpatialConvolution Lx Ly K φ (s,z.2)) z.1 =
      periodicSpatialConvolution Lx Ly K (partialX φ) z := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun w => K w.2*φ (w.1-w.2.1,z.2-w.2.2)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun w => K w.2*partialX φ (w.1-w.2.1,z.2-w.2.2)
  have hs : Continuous (fun w : ℝ × (ℝ × ℝ) => (w.1-w.2.1,z.2-w.2.2)) :=
    (continuous_fst.sub continuous_snd.fst).prodMk (continuous_const.sub continuous_snd.snd)
  have hF : Continuous F := (hK.comp continuous_snd).mul (hφ.continuous.comp hs)
  have hG : Continuous G := (hK.comp continuous_snd).mul ((smooth_partialX _ hφ).continuous.comp hs)
  have hd (t : ℝ) (u : ℝ × ℝ) : HasDerivAt (fun s => F (s,u)) (G (t,u)) t := by
    have hh := ((smooth_slice_derivative_x φ hφ (t-u.1) (z.2-u.2)).comp t
      ((hasDerivAt_id t).sub_const u.1)).const_mul (K u)
    convert hh using 1 <;> simp [F,G,Function.comp_def]
  have hh := (hasDerivAt_rectIntegral_parameter Lx Ly F G hF hG hd z.1).deriv
  have he : (fun s => periodicSpatialConvolution Lx Ly K φ (s,z.2)) =
      fun s => rectIntegral Lx Ly (fun x y => F (s,(x,y))) := by
    funext s
    exact periodicSpatialConvolution_commuted Lx Ly hLx hLy K φ hpK hpφ (s,z.2)
  change deriv (fun s => periodicSpatialConvolution Lx Ly K φ (s,z.2)) z.1 = _
  rw [he,hh]
  exact (periodicSpatialConvolution_commuted Lx Ly hLx hLy K (partialX φ) hpK
    (periodicXY_partialX φ Lx Ly hφ hpφ) z).symm

theorem coordinateY_periodicSpatialConvolution (Lx Ly : ℝ) (hLx : 0 ≤ Lx) (hLy : 0 ≤ Ly)
    (K φ : ℝ × ℝ → ℝ) (hK : Continuous K) (hpK : PeriodicXY K Lx Ly)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ Lx Ly) (z : ℝ × ℝ) :
    deriv (fun s => periodicSpatialConvolution Lx Ly K φ (z.1,s)) z.2 =
      periodicSpatialConvolution Lx Ly K (partialY φ) z := by
  let F : ℝ × (ℝ × ℝ) → ℝ := fun w => K w.2*φ (z.1-w.2.1,w.1-w.2.2)
  let G : ℝ × (ℝ × ℝ) → ℝ := fun w => K w.2*partialY φ (z.1-w.2.1,w.1-w.2.2)
  have hs : Continuous (fun w : ℝ × (ℝ × ℝ) => (z.1-w.2.1,w.1-w.2.2)) :=
    (continuous_const.sub continuous_snd.fst).prodMk (continuous_fst.sub continuous_snd.snd)
  have hF : Continuous F := (hK.comp continuous_snd).mul (hφ.continuous.comp hs)
  have hG : Continuous G := (hK.comp continuous_snd).mul ((smooth_partialY _ hφ).continuous.comp hs)
  have hd (t : ℝ) (u : ℝ × ℝ) : HasDerivAt (fun s => F (s,u)) (G (t,u)) t := by
    have hh := ((smooth_slice_derivative_y φ hφ (z.1-u.1) (t-u.2)).comp t
      ((hasDerivAt_id t).sub_const u.2)).const_mul (K u)
    convert hh using 1 <;> simp [F,G,Function.comp_def]
  have hh := (hasDerivAt_rectIntegral_parameter Lx Ly F G hF hG hd z.2).deriv
  have he : (fun s => periodicSpatialConvolution Lx Ly K φ (z.1,s)) =
      fun s => rectIntegral Lx Ly (fun x y => F (s,(x,y))) := by
    funext s
    exact periodicSpatialConvolution_commuted Lx Ly hLx hLy K φ hpK hpφ (z.1,s)
  change deriv (fun s => periodicSpatialConvolution Lx Ly K φ (z.1,s)) z.2 = _
  rw [he,hh]
  exact (periodicSpatialConvolution_commuted Lx Ly hLx hLy K (partialY φ) hpK
    (periodicXY_partialY φ Lx Ly hφ hpφ) z).symm

end
end LSV
