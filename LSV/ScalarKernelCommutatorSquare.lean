import LSV.ScalarPeriodicSmoothing
import LSV.IntegralKernelSquare

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem periodic_reflection_integral_centered (L : ℝ) (hL : 0<L)
    (f : ℝ → ℝ) (hp : Function.Periodic f L) (x : ℝ) :
    (∫ y in Icc 0 L, f (x-y))=∫ z in Icc (-(L/2)) (L/2), f z := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_sub_left]
  have he := hp.intervalIntegral_add_eq (x-L) (-(L/2))
  rw [show x-L+L=x by ring,show -(L/2)+L=L/2 by ring] at he
  rw [sub_zero,he,intervalIntegral.integral_of_le (by linarith : -(L/2)≤L/2),
    ← integral_Icc_eq_integral_Ioc]

theorem periodic_shift_integral_centered (L : ℝ) (hL : 0<L)
    (f : ℝ → ℝ) (hp : Function.Periodic f L) (y : ℝ) :
    (∫ x in Icc 0 L, f (x-y))=∫ z in Icc (-(L/2)) (L/2), f z := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_comp_sub_right]
  have he := hp.intervalIntegral_add_eq (-y) (-(L/2))
  rw [show -y+L=L-y by ring,show -(L/2)+L=L/2 by ring] at he
  rw [zero_sub,he,intervalIntegral.integral_of_le (by linarith : -(L/2)≤L/2),
    ← integral_Icc_eq_integral_Ioc]

namespace ScalarPeriodicKernel
variable {L : ℝ}

theorem centered_mass (K : ScalarPeriodicKernel L) (hL : 0<L)
    (hm : (∫ z in Icc 0 L, K.value z)=1) :
    (∫ z in Icc (-(L/2)) (L/2), K.value z)=1 := by
  have he := periodic_shift_integral_centered L hL K.value K.periodic 0
  simpa only [sub_zero,hm] using he.symm

theorem nonnegative_convolution_square (K : ScalarPeriodicKernel L) (hL : 0<L)
    (hn : ∀ z, 0≤K.value z) (hm : (∫ z in Icc 0 L, K.value z)=1)
    (q : ℝ → ℝ) (hq : Integrable q (volume.restrict (Icc 0 L)))
    (hs : Integrable (fun y => (q y)^2) (volume.restrict (Icc 0 L))) :
    (∫ x in Icc 0 L, (∫ y in Icc 0 L, K.value (x-y)*q y)^2)≤
      ∫ y in Icc 0 L, (q y)^2 := by
  obtain ⟨C,_,hC⟩ := K.bounded hL
  have hr (x : ℝ) : (∫ y in Icc 0 L, |K.value (x-y)|)≤1 := by
    simp_rw [abs_of_nonneg (hn _)]
    exact ((periodic_reflection_integral_centered L hL _ K.periodic x).trans
      (K.centered_mass hL hm)).le
  have hc (y : ℝ) : (∫ x in Icc 0 L, |K.value (x-y)|)≤1 := by
    simp_rw [abs_of_nonneg (hn _)]
    exact ((periodic_shift_integral_centered L hL _ K.periodic y).trans
      (K.centered_mass hL hm)).le
  have hh := bounded_kernel_square_estimate (volume.restrict (Icc 0 L))
    (volume.restrict (Icc 0 L)) (fun w => K.value (w.1-w.2))
    (K.smooth.continuous.comp (continuous_fst.sub continuous_snd)) C 1
    (fun w => hC (w.1-w.2)) zero_le_one hr hc q hq hs
  simpa only [one_pow,one_mul] using hh.2

/-- Row control of the differentiated commutator by the first derivative
moment of the kernel. Periodic shifts are made before applying Lipschitzness. -/
theorem derivative_commutator_row (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (M : ℝ)
    (hM : (∫ z in Icc (-(L/2)) (L/2), |z| * |K.derivative.value z|)≤M) (x : ℝ) :
    (∫ y in Icc 0 L, |(P.value y-P.value x)*K.derivative.value (x-y)|)≤(B:ℝ)*M := by
  let f := fun z => |(P.value (x-z)-P.value x)*K.derivative.value z|
  have hp : Function.Periodic f L := by
    intro z
    dsimp [f]
    rw [show x-(z+L)=(x-z)-L by ring,P.periodic.sub_eq,K.derivative.periodic]
  have he : (fun y => |(P.value y-P.value x)*K.derivative.value (x-y)|)=
      (fun y => f (x-y)) := by funext y; simp [f]
  rw [he,periodic_reflection_integral_centered L hL f hp]
  have hc : Continuous f :=
    (((P.smooth.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
      K.derivative.smooth.continuous).abs
  have hb (z : ℝ) : f z≤(B:ℝ)*(|z| * |K.derivative.value z|) := by
    have hh := hP.dist_le_mul (x-z) x
    simp only [Real.dist_eq,sub_sub_cancel_left,abs_neg] at hh
    dsimp [f]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by ring)
  have hi := integral_mono_ae (μ := volume.restrict (Icc (-(L/2)) (L/2))) hc.integrableOn_Icc
    ((continuous_const.mul (continuous_abs.mul K.derivative.smooth.continuous.abs)).integrableOn_Icc)
    (ae_of_all _ hb)
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hM B.coe_nonneg)

theorem derivative_commutator_column (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (M : ℝ)
    (hM : (∫ z in Icc (-(L/2)) (L/2), |z| * |K.derivative.value z|)≤M) (y : ℝ) :
    (∫ x in Icc 0 L, |(P.value y-P.value x)*K.derivative.value (x-y)|)≤(B:ℝ)*M := by
  let f := fun z => |(P.value y-P.value (z+y))*K.derivative.value z|
  have hp : Function.Periodic f L := by
    intro z
    dsimp [f]
    rw [show z+L+y=(z+y)+L by ring,P.periodic,K.derivative.periodic]
  have he : (fun x => |(P.value y-P.value x)*K.derivative.value (x-y)|)=
      (fun x => f (x-y)) := by funext x; simp [f]
  rw [he,periodic_shift_integral_centered L hL f hp]
  have hc : Continuous f :=
    ((continuous_const.sub (P.smooth.continuous.comp (continuous_id.add continuous_const))).mul
      K.derivative.smooth.continuous).abs
  have hb (z : ℝ) : f z≤(B:ℝ)*(|z| * |K.derivative.value z|) := by
    have hh := hP.dist_le_mul y (z+y)
    simp only [Real.dist_eq,sub_add_cancel_right,abs_neg] at hh
    dsimp [f]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_eq (by ring)
  have hi := integral_mono_ae (μ := volume.restrict (Icc (-(L/2)) (L/2))) hc.integrableOn_Icc
    ((continuous_const.mul (continuous_abs.mul K.derivative.smooth.continuous.abs)).integrableOn_Icc)
    (ae_of_all _ hb)
  simp only [Pi.mul_apply] at hi
  rw [integral_const_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_left hM B.coe_nonneg)

/-- Schur control of the full first-order energy error. The constant uses
only the coefficient bound, its Lipschitz constant and a kernel derivative
moment; the pointwise derivative bound is used for integrability only. -/
theorem firstOrder_kernel_square (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (hn : ∀ z, 0≤K.value z) (hm : (∫ z in Icc 0 L, K.value z)=1)
    (A : ℝ) (hA : 0≤A) (hPa : ∀ y, |P.value y|≤A)
    (B : NNReal) (hP : LipschitzWith B P.value) (M : ℝ) (hMn : 0≤M)
    (hM : (∫ z in Icc (-(L/2)) (L/2), |z| * |K.derivative.value z|)≤M)
    (q : ℝ → ℝ) (hq : Integrable q (volume.restrict (Icc 0 L)))
    (hs : Integrable (fun y => (q y)^2) (volume.restrict (Icc 0 L))) :
    (∫ x in Icc 0 L, (∫ y in Icc 0 L,
      ((P.value y-P.value x)*K.derivative.value (x-y)+P.value y*K.value (x-y))*q y)^2)≤
      ((B:ℝ)*M+A)^2*(∫ y in Icc 0 L, (q y)^2) := by
  let H := fun w : ℝ × ℝ =>
    (P.value w.2-P.value w.1)*K.derivative.value (w.1-w.2)+P.value w.2*K.value (w.1-w.2)
  have hH : Continuous H :=
    (((P.smooth.continuous.comp continuous_snd).sub (P.smooth.continuous.comp continuous_fst)).mul
      (K.derivative.smooth.continuous.comp (continuous_fst.sub continuous_snd))).add
      ((P.smooth.continuous.comp continuous_snd).mul
        (K.smooth.continuous.comp (continuous_fst.sub continuous_snd)))
  obtain ⟨C,hC,hKC⟩ := K.bounded hL
  obtain ⟨D,hD,hKD⟩ := K.derivative.bounded hL
  have hb (w : ℝ × ℝ) : |H w|≤(2*A)*D+A*C := by
    dsimp [H]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply add_le_add
    · exact mul_le_mul ((abs_sub _ _).trans (by linarith [hPa w.2,hPa w.1]))
        (hKD _) (abs_nonneg _) (by positivity)
    · exact mul_le_mul (hPa _) (hKC _) (abs_nonneg _) hA
  have hmassRow (x : ℝ) : (∫ y in Icc 0 L, K.value (x-y))=1 :=
    (periodic_reflection_integral_centered L hL _ K.periodic x).trans (K.centered_mass hL hm)
  have hmassCol (y : ℝ) : (∫ x in Icc 0 L, K.value (x-y))=1 :=
    (periodic_shift_integral_centered L hL _ K.periodic y).trans (K.centered_mass hL hm)
  have hpoint (x y : ℝ) : |H (x,y)|≤
      |(P.value y-P.value x)*K.derivative.value (x-y)|+A*K.value (x-y) := by
    apply (abs_add_le _ _).trans
    apply add_le_add le_rfl
    rw [abs_mul,abs_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_right (hPa y) (hn _)
  have hrow (x : ℝ) : (∫ y in Icc 0 L, |H (x,y)|)≤(B:ℝ)*M+A := by
    have ic : Integrable (fun y => |(P.value y-P.value x)*K.derivative.value (x-y)|)
        (volume.restrict (Icc 0 L)) := (((P.smooth.continuous.sub continuous_const).mul
      (K.derivative.smooth.continuous.comp (continuous_const.sub continuous_id))).abs).integrableOn_Icc
    have ik : Integrable (fun y => A*K.value (x-y)) (volume.restrict (Icc 0 L)) :=
      (continuous_const.mul (K.smooth.continuous.comp
      (continuous_const.sub continuous_id))).integrableOn_Icc (a := 0) (b := L)
    have hi := integral_mono_ae ((hH.comp (continuous_const.prodMk continuous_id)).abs.integrableOn_Icc)
      (ic.add ik) (ae_of_all _ (hpoint x))
    simp only [Pi.add_apply] at hi
    rw [integral_add ic ik,integral_const_mul,hmassRow,mul_one] at hi
    exact hi.trans (add_le_add (K.derivative_commutator_row P hL B hP M hM x) le_rfl)
  have hcol (y : ℝ) : (∫ x in Icc 0 L, |H (x,y)|)≤(B:ℝ)*M+A := by
    have ic : Integrable (fun x => |(P.value y-P.value x)*K.derivative.value (x-y)|)
        (volume.restrict (Icc 0 L)) := (((continuous_const.sub P.smooth.continuous).mul
      (K.derivative.smooth.continuous.comp (continuous_id.sub continuous_const))).abs).integrableOn_Icc
    have ik : Integrable (fun x => A*K.value (x-y)) (volume.restrict (Icc 0 L)) :=
      (continuous_const.mul (K.smooth.continuous.comp
      (continuous_id.sub continuous_const))).integrableOn_Icc (a := 0) (b := L)
    have hi := integral_mono_ae ((hH.comp (continuous_id.prodMk continuous_const)).abs.integrableOn_Icc)
      (ic.add ik) (ae_of_all _ (fun x => hpoint x y))
    simp only [Pi.add_apply] at hi
    rw [integral_add ic ik,integral_const_mul,hmassCol,mul_one] at hi
    exact hi.trans (add_le_add (K.derivative_commutator_column P hL B hP M hM y) le_rfl)
  exact (bounded_kernel_square_estimate _ _ H hH _ _ hb (by positivity) hrow hcol q hq hs).2

end ScalarPeriodicKernel
end
end LSV
