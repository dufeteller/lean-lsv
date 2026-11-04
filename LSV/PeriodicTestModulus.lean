import LSV.RectangleFrechetDerivative

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Global bounds for a periodic lift come from the actual compact quotient,
not from a bound imposed on all real representatives. -/
theorem continuous_periodic_global_bound (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hp : PeriodicXY F Lx Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |F z| ≤ C := by
  obtain ⟨f,hf⟩ := periodic_test_descends Lx Ly hLx hLy F hF hp
  refine ⟨‖f‖,norm_nonneg _,?_⟩
  intro z
  rw [← hf z]
  exact f.norm_coe_le_norm _

/-- FTC gives a uniform translation bound from a proved derivative bound. -/
theorem scalar_translation_uniform_bound (F F' : ℝ → ℝ) (hF' : Continuous F')
    (hd : ∀ x, HasDerivAt F (F' x) x) (C : ℝ) (hb : ∀ x, |F' x| ≤ C) (x h : ℝ) :
    |F (x+h)-F x| ≤ |h| *C := by
  have hh := scalar_translation_pointwise F F' hF' hd x h
  have hi : (∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|) ≤ C := by
    have hc : Continuous (fun s : ℝ => |F' (x+s*h)|) :=
      (hF'.comp (continuous_const.add (continuous_id.mul_const h))).abs
    have hle : (∫ s in Icc (0:ℝ) 1, |F' (x+s*h)|) ≤ (∫ _s in Icc (0:ℝ) 1, C) :=
      integral_mono hc.integrableOn_Icc (integrable_const C)
      (fun s => hb (x+s*h))
    simpa using hle
  exact hh.trans (mul_le_mul_of_nonneg_left hi (abs_nonneg h))

/-- A smooth periodic test has a global modulus measured in the physical
circle distances, including translations across a period boundary. -/
theorem smooth_periodic_test_torus_modulus (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hp : PeriodicXY φ Lx Ly) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z h : ℝ × ℝ,
      |φ (z.1+h.1,z.2+h.2)-φ z| ≤
        C*(‖(h.1 : AddCircle Lx)‖+‖(h.2 : AddCircle Ly)‖) := by
  obtain ⟨Cx,hCx,hx⟩ := continuous_periodic_global_bound Lx Ly hLx hLy (partialX φ)
    (smooth_partialX _ hφ).continuous (periodicXY_partialX φ Lx Ly hφ hp)
  obtain ⟨Cy,hCy,hy⟩ := continuous_periodic_global_bound Lx Ly hLx hLy (partialY φ)
    (smooth_partialY _ hφ).continuous (periodicXY_partialY φ Lx Ly hφ hp)
  refine ⟨Cx+Cy,add_nonneg hCx hCy,?_⟩
  intro z h
  let k : ℝ × ℝ := (wrappedCoordinate Lx h.1,wrappedCoordinate Ly h.2)
  rw [periodicXY_translation_wrapped φ Lx Ly hp z h]
  have hxb := scalar_translation_uniform_bound (fun x => φ (x,z.2+k.2))
    (fun x => partialX φ (x,z.2+k.2))
    ((smooth_partialX _ hφ).continuous.comp (continuous_id.prodMk continuous_const))
    (fun x => smooth_slice_derivative_x φ hφ x (z.2+k.2)) Cx
    (fun x => hx (x,z.2+k.2)) z.1 k.1
  have hyb := scalar_translation_uniform_bound (fun y => φ (z.1,y))
    (fun y => partialY φ (z.1,y))
    ((smooth_partialY _ hφ).continuous.comp (continuous_const.prodMk continuous_id))
    (fun y => smooth_slice_derivative_y φ hφ z.1 y) Cy
    (fun y => hy (z.1,y)) z.2 k.2
  have htri := abs_sub_le (φ (z.1+k.1,z.2+k.2)) (φ (z.1,z.2+k.2)) (φ z)
  have hkx : |k.1|=‖(h.1 : AddCircle Lx)‖ := wrappedCoordinate_abs Lx h.1
  have hky : |k.2|=‖(h.2 : AddCircle Ly)‖ := wrappedCoordinate_abs Ly h.2
  rw [hkx] at hxb
  rw [hky] at hyb
  change |φ (z.1+k.1,z.2+k.2)-φ z| ≤ _
  nlinarith [norm_nonneg (h.1 : AddCircle Lx),norm_nonneg (h.2 : AddCircle Ly)]
end
end LSV
