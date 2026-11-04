import LSV.GridConvolutionKernelError

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Only the real time variable is translated; the rectangular spatial
measure is kept fixed. Integral invariance follows from Fubini and Haar
invariance in time, not from a false spatial Haar assumption. -/
theorem space_time_translate_L1 (ν : Measure (ℝ × ℝ)) [SFinite ν]
    (E : ℝ × (ℝ × ℝ) → ℝ) (hE : Integrable E (volume.prod ν)) (h : ℝ) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => E (w.1+h,w.2)) (volume.prod ν) ∧
    (∫ w : ℝ × (ℝ × ℝ), |E (w.1+h,w.2)| ∂(volume.prod ν))=
      (∫ w, |E w| ∂(volume.prod ν)) := by
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) h).prod (MeasurePreserving.id ν)
  have hs : Integrable (fun w : ℝ × (ℝ × ℝ) => E (w.1+h,w.2)) (volume.prod ν) :=
    hmp.integrable_comp_of_integrable hE
  refine ⟨hs,?_⟩
  rw [integral_prod _ hs.abs,integral_prod _ hE.abs]
  exact integral_add_right_eq_self (fun t => ∫ z, |E (t,z)| ∂ν) h

/-- A genuine L1 approximation controls the time translations of the target
by those of its approximation. The bound is 2 times the approximation error,
with no compactness or subsequence supplied as an analytic assumption. -/
theorem space_time_translation_transfer (ν : Measure (ℝ × ℝ)) [SFinite ν]
    (P Q : ℝ × (ℝ × ℝ) → ℝ) (h : ℝ)
    (hError : Integrable (fun w => P w-Q w) (volume.prod ν))
    (hQ : Integrable (fun w : ℝ × (ℝ × ℝ) => Q (w.1+h,w.2)-Q w) (volume.prod ν))
    (e b : ℝ) (he : (∫ w, |P w-Q w| ∂(volume.prod ν)) ≤ e)
    (hb : (∫ w : ℝ × (ℝ × ℝ), |Q (w.1+h,w.2)-Q w| ∂(volume.prod ν)) ≤ b) :
    Integrable (fun w : ℝ × (ℝ × ℝ) => P (w.1+h,w.2)-P w) (volume.prod ν) ∧
    (∫ w : ℝ × (ℝ × ℝ), |P (w.1+h,w.2)-P w| ∂(volume.prod ν)) ≤ 2*e+b := by
  let E := fun w => P w-Q w
  have hshift := space_time_translate_L1 ν E hError h
  have hIdent (w : ℝ × (ℝ × ℝ)) : P (w.1+h,w.2)-P w=
      E (w.1+h,w.2)+(Q (w.1+h,w.2)-Q w)-E w := by dsimp [E]; ring
  have hi : Integrable (fun w : ℝ × (ℝ × ℝ) => P (w.1+h,w.2)-P w) (volume.prod ν) := by
    simp_rw [hIdent]
    exact (hshift.1.add hQ).sub hError
  refine ⟨hi,?_⟩
  have hdom : Integrable (fun w : ℝ × (ℝ × ℝ) => |E (w.1+h,w.2)|+|Q (w.1+h,w.2)-Q w|+|E w|)
      (volume.prod ν) := (hshift.1.abs.add hQ.abs).add hError.abs
  have hineq (w : ℝ × (ℝ × ℝ)) : |P (w.1+h,w.2)-P w| ≤
      |E (w.1+h,w.2)|+|Q (w.1+h,w.2)-Q w|+|E w| := by
    rw [hIdent]
    have h1 := abs_sub_le (E (w.1+h,w.2)+(Q (w.1+h,w.2)-Q w)) 0 (E w)
    have h2 := abs_add_le (E (w.1+h,w.2)) (Q (w.1+h,w.2)-Q w)
    simp only [sub_zero,zero_sub,abs_neg] at h1
    linarith
  have hInt := integral_mono hi.abs hdom hineq
  have hEi : Integrable E (volume.prod ν) := hError
  have hsum : Integrable (fun w : ℝ × (ℝ × ℝ) => |E (w.1+h,w.2)|+|Q (w.1+h,w.2)-Q w|)
      (volume.prod ν) := hshift.1.abs.add hQ.abs
  rw [integral_add hsum hEi.abs,
    integral_add hshift.1.abs hQ.abs,hshift.2] at hInt
  change (∫ w : ℝ × (ℝ × ℝ), |P (w.1+h,w.2)-P w| ∂(volume.prod ν)) ≤
    (∫ w, |P w-Q w| ∂(volume.prod ν))+
    (∫ w : ℝ × (ℝ × ℝ), |Q (w.1+h,w.2)-Q w| ∂(volume.prod ν))+
    (∫ w, |P w-Q w| ∂(volume.prod ν)) at hInt
  linarith
end
end LSV
