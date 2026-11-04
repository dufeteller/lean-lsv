import LSV.ScalarDerivativeSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel
variable {L : ℝ}

theorem mul_input_integrable (P : ScalarPeriodicKernel L) (hL : 0<L)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L))) :
    Integrable (fun y => P.value y*f y) (volume.restrict (Icc 0 L)) := by
  obtain ⟨C,_,hC⟩ := P.bounded hL
  have h := hf.mul_bdd P.smooth.continuous.aestronglyMeasurable
    (ae_of_all _ (fun y => by simpa only [Real.norm_eq_abs] using hC y))
  simpa only [mul_comm] using h

def firstOrderConvolution (K P : ScalarPeriodicKernel L) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  K.derivative.densityConvolution (fun y => P.value y*f y) x-
    P.value x*K.derivative.densityConvolution f x+K.densityConvolution (fun y => P.value y*f y) x

theorem firstOrderConvolution_identity (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L))) (x : ℝ) :
    K.firstOrderConvolution P f x=∫ y in Icc 0 L,
      ((P.value y-P.value x)*K.derivative.value (x-y)+P.value y*K.value (x-y))*f y := by
  have hPf := P.mul_input_integrable hL f hf
  have i₁ := K.derivative.densityConvolution_integrable hL _ hPf x
  have i₂ := (K.derivative.densityConvolution_integrable hL f hf x).const_mul (P.value x)
  have i₃ := K.densityConvolution_integrable hL _ hPf x
  have i₁₂ : Integrable (fun y => P.value y*f y*K.derivative.value (x-y)-
      P.value x*(f y*K.derivative.value (x-y))) (volume.restrict (Icc 0 L)) := i₁.sub i₂
  unfold firstOrderConvolution densityConvolution
  rw [← integral_const_mul,← integral_sub i₁ i₂,← integral_add i₁₂ i₃]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; ring)

theorem firstOrderConvolution_continuous (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (f : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L))) :
    Continuous (K.firstOrderConvolution P f) :=
  ((K.derivative.densityConvolution_continuous hL _ (P.mul_input_integrable hL f hf)).sub
    (P.smooth.continuous.mul (K.derivative.densityConvolution_continuous hL f hf))).add
    (K.densityConvolution_continuous hL _ (P.mul_input_integrable hL f hf))

/-- A differentiated commutator plus an L2 lower-order source. All constants
are independent of the pointwise size of the kernel derivative. -/
theorem firstOrder_plus_source_square (K P : ScalarPeriodicKernel L) (hL : 0<L)
    (hn : ∀ z, 0≤K.value z) (hm : (∫ z in Icc 0 L, K.value z)=1)
    (A : ℝ) (hA : 0≤A) (hPa : ∀ y, |P.value y|≤A)
    (B : NNReal) (hP : LipschitzWith B P.value) (M : ℝ) (hMn : 0≤M)
    (hM : (∫ z in Icc (-(L/2)) (L/2), |z| * |K.derivative.value z|)≤M)
    (f g : ℝ → ℝ) (hf : Integrable f (volume.restrict (Icc 0 L)))
    (hg : Integrable g (volume.restrict (Icc 0 L)))
    (hf2 : Integrable (fun y => (f y)^2) (volume.restrict (Icc 0 L)))
    (hg2 : Integrable (fun y => (g y)^2) (volume.restrict (Icc 0 L))) :
    (∫ x in Icc 0 L, (K.firstOrderConvolution P f x+K.densityConvolution g x)^2)≤
      2*((B:ℝ)*M+A)^2*(∫ y in Icc 0 L, (f y)^2)+2*(∫ y in Icc 0 L, (g y)^2) := by
  have hc := K.firstOrderConvolution_continuous P hL f hf
  have hgcont := K.densityConvolution_continuous hL g hg
  have hi₁ : Integrable (fun x => (K.firstOrderConvolution P f x)^2) (volume.restrict (Icc 0 L)) :=
    (hc.pow 2).integrableOn_Icc
  have hi₂ : Integrable (fun x => (K.densityConvolution g x)^2) (volume.restrict (Icc 0 L)) :=
    (hgcont.pow 2).integrableOn_Icc
  have hb := integral_mono_ae (μ := volume.restrict (Icc 0 L))
    (((hc.add hgcont).pow 2).integrableOn_Icc)
    ((hi₁.const_mul 2).add (hi₂.const_mul 2)) (ae_of_all _ (fun x => by
      change (K.firstOrderConvolution P f x+K.densityConvolution g x)^2≤
        2*(K.firstOrderConvolution P f x)^2+2*(K.densityConvolution g x)^2
      nlinarith [sq_nonneg (K.firstOrderConvolution P f x-K.densityConvolution g x)]))
  simp only [Pi.add_apply,Pi.pow_apply] at hb
  rw [integral_add (hi₁.const_mul 2) (hi₂.const_mul 2),integral_const_mul,integral_const_mul] at hb
  have hh := K.firstOrder_kernel_square P hL hn hm A hA hPa B hP M hMn hM f hf hf2
  simp_rw [← K.firstOrderConvolution_identity P hL f hf] at hh
  have hg' := K.nonnegative_convolution_square hL hn hm g hg hg2
  have hg'' : (∫ x in Icc 0 L, (K.densityConvolution g x)^2)≤∫ y in Icc 0 L, (g y)^2 := by
    simpa only [densityConvolution,mul_comm] using hg'
  nlinarith

end ScalarPeriodicKernel

namespace SmoothPeriodicScalarInput

def scalarDifferentiatedSource (d : SmoothPeriodicScalarInput) (Q : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  partialY d.a tx*Q tx+(partialY (partialY d.a) tx+partialY d.a tx)*d.weakDensity tx

theorem differentiated_source_integrable (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hq2 : Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L))
    (hQ2 : Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L)) :
    Integrable (d.scalarDifferentiatedSource Q) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (d.scalarDifferentiatedSource Q tx)^2) (activePriceMeasure d.T d.L) := by
  have hax := (smooth_partialY d.a d.smooth_a).continuous
  have haxx := (smooth_partialY (partialY d.a) (smooth_partialY d.a d.smooth_a)).continuous
  have i₁ := scalar_periodic_product_integrable d.T d.L Q (partialY d.a) hQ.2.1 hax
  have i₂ := scalar_periodic_product_integrable d.T d.L d.weakDensity
    (fun tx => partialY (partialY d.a) tx+partialY d.a tx) hQ.1 (haxx.add hax)
  refine ⟨?_,?_⟩
  · convert i₁.add i₂ using 1
    funext tx
    dsimp [scalarDifferentiatedSource]
    ring
  · exact integrable_square_add (hax.aestronglyMeasurable.mul hQ.2.1.aestronglyMeasurable)
      ((haxx.add hax).aestronglyMeasurable.mul hQ.1.aestronglyMeasurable)
      (scalar_periodic_square_product_integrable _ _ _ _ hQ2 hax)
      (scalar_periodic_square_product_integrable _ _ _ _ hq2 (haxx.add hax))

/-- The error in the equation for the first spatial derivative has a square
budget uniform in the smoothing radius. Only the H1 regularity already proved
for the same density is used; no second derivative of q is a premise. -/
theorem compact_differentiated_error_square_uniform (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (hq2 : Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L))
    (hQ2 : Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L)) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ : ℝ, ∀ hδ : 0<δ, δ<d.L/2 →
      let K := scalarCompactKernel d.L δ d.hL hδ
      (∫ tx, (d.smoothedFirstOrderError K.derivative tx.1 tx.2)^2 ∂d.scalarOccupationBase)≤C := by
  obtain ⟨_,A,B,_,hA,ha,hLip⟩ := d.parabolic_coefficient_budgets
  obtain ⟨hg,hg2⟩ := d.differentiated_source_integrable Q hQ hq2 hQ2
  rw [← d.scalarOccupationBase_eq_active] at hg hg2 hQ2
  have hQi : Integrable Q d.scalarOccupationBase := by rw [d.scalarOccupationBase_eq_active]; exact hQ.2.1
  let D := ((B:ℝ)*scalarBumpDerivativeMoment+A)^2
  let C := 2*D*(∫ tx, (Q tx)^2 ∂d.scalarOccupationBase)+
    2*(∫ tx, (d.scalarDifferentiatedSource Q tx)^2 ∂d.scalarOccupationBase)
  refine ⟨C,by dsimp [C,D]; positivity,?_⟩
  intro δ hδ hsmall
  let K := scalarCompactKernel d.L δ d.hL hδ
  have hc : Continuous (fun tx : ℝ × ℝ => d.smoothedFirstOrderError K.derivative tx.1 tx.2) :=
    ((d.smoothedFlux_joint_continuous K.derivative.derivative).sub
      (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K.derivative.derivative))).add
      (d.smoothedFlux_joint_continuous K.derivative)
  have hei : Integrable (fun tx : ℝ × ℝ => (d.smoothedFirstOrderError K.derivative tx.1 tx.2)^2)
      d.scalarOccupationBase := continuous_rect_integrable d.T d.L
        (fun t x => (d.smoothedFirstOrderError K.derivative t x)^2) (hc.pow 2)
  have hb : (fun t => ∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K.derivative t x)^2)
      ≤ᵐ[compactTimeMeasure d.T] (fun t => 2*D*(∫ y in Icc 0 d.L, (Q (t,y))^2)+
        2*(∫ y in Icc 0 d.L, (d.scalarDifferentiatedSource Q (t,y))^2)) := by
    filter_upwards [d.differentiated_error_convolution Q hQ K,hQi.prod_right_ae,hQ2.prod_right_ae,
      hg.prod_right_ae,hg2.prod_right_ae,ae_restrict_mem measurableSet_Icc] with t ht hti hts hgi hgs htime
    let P : ScalarPeriodicKernel d.L := ⟨fun y => d.a (t,y),
      d.smooth_a.comp (contDiff_const.prodMk contDiff_id),d.periodic_a t⟩
    have he : (∫ x in Icc 0 d.L, (d.smoothedFirstOrderError K.derivative t x)^2)=
        ∫ x in Icc 0 d.L, (K.firstOrderConvolution P (fun y => Q (t,y)) x+
          K.densityConvolution (fun y => d.scalarDifferentiatedSource Q (t,y)) x)^2 :=
      integral_congr_ae (ht.mono (fun x hx => congrArg (fun u : ℝ => u^2) hx))
    rw [he]
    exact K.firstOrder_plus_source_square P d.hL (scalarCompactKernel_nonnegative _ _ _ _)
      (scalarCompactKernel_mass _ _ _ _ hsmall) A hA (fun y => (ha t htime y).2) B (hLip t htime)
      scalarBumpDerivativeMoment scalarBumpDerivativeMoment_nonnegative
      (scalarCompactKernel_derivative_budget _ _ _ _ hsmall) _ _ hti hgi hts hgs
  have hi := integral_mono_ae hei.integral_prod_left
    ((hQ2.integral_prod_left.const_mul (2*D)).add (hg2.integral_prod_left.const_mul 2)) hb
  simp only [Pi.add_apply] at hi
  rw [integral_add (hQ2.integral_prod_left.const_mul (2*D)) (hg2.integral_prod_left.const_mul 2),
    integral_const_mul,integral_const_mul,← integral_prod _ hQ2,← integral_prod _ hg2,
    ← integral_prod _ hei] at hi
  exact hi

end SmoothPeriodicScalarInput
end
end LSV
