import LSV.ScalarConstructedH2

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarForwardTest (φ : ℝ × ℝ → ℝ) (tx : ℝ × ℝ) : ℝ :=
  (partialY (partialY φ) tx-partialY φ tx)/2

theorem scalarForwardTest_smooth (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (scalarForwardTest φ) :=
  ((smooth_partialY _ (smooth_partialY φ hφ)).sub (smooth_partialY φ hφ)).div_const 2

theorem scalarForwardTest_periodic (L : ℝ) (φ : scalarPeriodicTests L) :
    ∀ t, Function.Periodic (fun x => scalarForwardTest φ (t,x)) L := by
  have h₁ := partialY_spatial_periodic _ φ.property.1 L φ.property.2
  have h₂ := partialY_spatial_periodic _ (smooth_partialY _ φ.property.1) L h₁
  intro t x
  simp only [scalarForwardTest,h₁ t x,h₂ t x]

namespace SmoothPeriodicScalarInput

theorem smoothedFlux_test_ibp (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (φ : scalarPeriodicTests d.L) (t : ℝ) :
    (∫ x in Icc 0 d.L,
      ((d.smoothedFlux K.derivative.derivative t x+d.smoothedFlux K.derivative t x)/2)*φ (t,x))=
      ∫ x in Icc 0 d.L, d.smoothedFlux K t x*scalarForwardTest φ (t,x) := by
  let f := fun x => φ (t,x)
  let fx := fun x => partialY (φ : ℝ × ℝ → ℝ) (t,x)
  let fxx := fun x => partialY (partialY (φ : ℝ × ℝ → ℝ)) (t,x)
  have hf : Continuous f := φ.property.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hx : Continuous fx := (smooth_partialY _ φ.property.1).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hxx : Continuous fxx := (smooth_partialY _ (smooth_partialY _ φ.property.1)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hA (J : ScalarPeriodicKernel d.L) := (d.smoothedFlux_smooth_space J t).continuous
  have h₁ := periodic_ibp_Icc f fx (d.smoothedFlux K.derivative t)
    (d.smoothedFlux K.derivative.derivative t) d.L d.hL.le (φ.property.2 t)
    (d.smoothedFlux_periodic K.derivative t) (smooth_slice_derivative_y _ φ.property.1 t)
    (fun x => K.derivative.weightedAverage_hasDerivAt d.hL _ _ x) hx (hA _)
  have h₂ := periodic_ibp_Icc fx fxx (d.smoothedFlux K t)
    (d.smoothedFlux K.derivative t) d.L d.hL.le
    (partialY_spatial_periodic _ φ.property.1 d.L φ.property.2 t)
    (d.smoothedFlux_periodic K t) (smooth_slice_derivative_y _ (smooth_partialY _ φ.property.1) t)
    (fun x => K.weightedAverage_hasDerivAt d.hL _ _ x) hxx (hA _)
  have h₃ := periodic_ibp_Icc f fx (d.smoothedFlux K t)
    (d.smoothedFlux K.derivative t) d.L d.hL.le (φ.property.2 t)
    (d.smoothedFlux_periodic K t) (smooth_slice_derivative_y _ φ.property.1 t)
    (fun x => K.weightedAverage_hasDerivAt d.hL _ _ x) hx (hA _)
  have i₁ : Integrable (fun x => f x*d.smoothedFlux K.derivative.derivative t x)
      (volume.restrict (Icc 0 d.L)) := (hf.mul (hA K.derivative.derivative)).integrableOn_Icc
  have i₂ : Integrable (fun x => f x*d.smoothedFlux K.derivative t x)
      (volume.restrict (Icc 0 d.L)) := (hf.mul (hA K.derivative)).integrableOn_Icc
  have i₃ : Integrable (fun x => fxx x*d.smoothedFlux K t x)
      (volume.restrict (Icc 0 d.L)) := (hxx.mul (hA K)).integrableOn_Icc
  have i₄ : Integrable (fun x => fx x*d.smoothedFlux K t x)
      (volume.restrict (Icc 0 d.L)) := (hx.mul (hA K)).integrableOn_Icc
  have he₁ : (fun x => ((d.smoothedFlux K.derivative.derivative t x+
      d.smoothedFlux K.derivative t x)/2)*φ (t,x))=
      (fun x => (f x*d.smoothedFlux K.derivative.derivative t x+
        f x*d.smoothedFlux K.derivative t x)/2) := by funext x; dsimp [f]; ring
  have he₂ : (fun x => d.smoothedFlux K t x*scalarForwardTest φ (t,x))=
      (fun x => (fxx x*d.smoothedFlux K t x-fx x*d.smoothedFlux K t x)/2) := by
    funext x; dsimp [fxx,fx,scalarForwardTest]; ring
  rw [he₁,he₂,integral_div,integral_div,integral_add i₁ i₂,integral_sub i₃ i₄]
  linarith

/-- Full smooth space-time testing for the actual smoothed law. Temporal
endpoint traces are included in the calculus before being set to zero. -/
theorem smoothed_time_test_equation (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (φ : scalarPeriodicTests d.L)
    (h0 : ∀ x, φ (0,x)=0) (hT : ∀ x, φ (d.T,x)=0) :
    (∫ tx, d.smoothedDensity K tx.1 tx.2*partialX (φ : ℝ × ℝ → ℝ) tx
      ∂d.scalarOccupationBase)+
    (∫ tx, d.smoothedFlux K tx.1 tx.2*scalarForwardTest φ tx
      ∂d.scalarOccupationBase)=0 := by
  let E := fun t => ∫ x in Icc 0 d.L, d.smoothedDensity K t x*φ (t,x)
  let F := fun tx : ℝ × ℝ => d.smoothedDensity K tx.1 tx.2*partialX (φ : ℝ × ℝ → ℝ) tx
  let G := fun tx : ℝ × ℝ => d.smoothedFlux K tx.1 tx.2*scalarForwardTest φ tx
  let H := fun tx : ℝ × ℝ =>
    ((d.smoothedFlux K.derivative.derivative tx.1 tx.2+d.smoothedFlux K.derivative tx.1 tx.2)/2)*φ tx
  have hE : Continuous E := continuous_parametric_integral_of_continuous
    ((d.smoothedDensity_joint_continuous K).mul φ.property.1.continuous) isCompact_Icc
  have hF : Continuous F := (d.smoothedDensity_joint_continuous K).mul
    (smooth_partialX _ φ.property.1).continuous
  have hG : Continuous G := (d.smoothedFlux_joint_continuous K).mul
    (scalarForwardTest_smooth _ φ.property.1).continuous
  have hH : Continuous H := (((d.smoothedFlux_joint_continuous K.derivative.derivative).add
    (d.smoothedFlux_joint_continuous K.derivative)).div_const 2).mul φ.property.1.continuous
  have hd : ∀ t∈Ioo 0 d.T, HasDerivAt E
      (∫ x in Icc 0 d.L, F (t,x)+G (t,x)) t := by
    intro t ht
    have hl : t/2<t := by linarith [ht.1]
    have hr : t<(t+d.T)/2 := by linarith [ht.2]
    have hloc : Icc (t/2) ((t+d.T)/2)⊆Ioo 0 d.T := by
      intro s hs; constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
    have he := hasDerivAt_integral_Icc_local
      (fun s x => d.smoothedDensity K s x*φ (s,x))
      (fun s x => F (s,x)+H (s,x)) 0 d.L (t/2) ((t+d.T)/2) t hl hr
      ((d.smoothedDensity_joint_continuous K).mul φ.property.1.continuous).continuousOn
      (hF.add hH).continuousOn
      (fun s hs x _ => by
        have h := (d.smoothedDensity_hasDerivAt_time K s (hloc hs) x).mul
          (smooth_slice_derivative_x _ φ.property.1 s x)
        rw [d.smoothedFlux_deriv,d.smoothedFlux_deriv] at h
        convert h using 1
        dsimp [F,H]
        ring)
    have heq : (∫ x in Icc 0 d.L, F (t,x)+H (t,x))=
        ∫ x in Icc 0 d.L, F (t,x)+G (t,x) := by
      have iF : Integrable (fun x => F (t,x)) (volume.restrict (Icc 0 d.L)) :=
        (hF.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      have iH : Integrable (fun x => H (t,x)) (volume.restrict (Icc 0 d.L)) :=
        (hH.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      have iG : Integrable (fun x => G (t,x)) (volume.restrict (Icc 0 d.L)) :=
        (hG.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
      rw [integral_add iF iH,integral_add iF iG]
      exact congrArg (fun z => (∫ x in Icc 0 d.L, F (t,x))+z) (d.smoothedFlux_test_ibp K φ t)
    exact heq ▸ he
  have hI : Continuous (fun t => ∫ x in Icc 0 d.L, F (t,x)+G (t,x)) :=
    continuous_parametric_integral_of_continuous (hF.add hG) isCompact_Icc
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le d.hT.le hE.continuousOn hd
    (hI.intervalIntegrable 0 d.T)
  have he0 : E 0=0 := by simp [E,h0]
  have heT : E d.T=0 := by simp [E,hT]
  rw [he0,heT,sub_self,intervalIntegral.integral_of_le d.hT.le,
    ← integral_Icc_eq_integral_Ioc] at he
  have iF : Integrable F d.scalarOccupationBase := continuous_rect_integrable d.T d.L (fun t x => F (t,x)) hF
  have iG : Integrable G d.scalarOccupationBase := continuous_rect_integrable d.T d.L (fun t x => G (t,x)) hG
  change (∫ tx, F tx ∂d.scalarOccupationBase)+(∫ tx, G tx ∂d.scalarOccupationBase)=0
  rw [← integral_add iF iG]
  exact (integral_prod _ (iF.add iG)).trans he

end SmoothPeriodicScalarInput
end
end LSV
