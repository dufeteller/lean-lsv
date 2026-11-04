import LSV.ScalarWeakConvolution

open MeasureTheory Set
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- Current in q_t=∂x J, using the genuine weak derivative Q of q. -/
def scalarParabolicCurrent (d : SmoothPeriodicScalarInput) (Q : ℝ × ℝ → ℝ)
    (tx : ℝ × ℝ) : ℝ :=
  (d.a tx*Q tx+partialY d.a tx*d.weakDensity tx+d.a tx*d.weakDensity tx)/2

/-- Divergence-form weak equation, including the actual initial datum. Both
integrations by parts come from previously proved weak identities. -/
theorem weakDensity_divergence_equation (d : SmoothPeriodicScalarInput)
    (Q : ℝ × ℝ → ℝ) (hQ : HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q)
    (χ β : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ d.L)
    (hβ : ContDiff ℝ ∞ β) (B : NNReal) (hLip : LipschitzWith B β) (hT : β d.T=0) :
    (∫ tx, d.weakDensity tx*(deriv β tx.1*χ tx.2) ∂activePriceMeasure d.T d.L)-
      (∫ tx, d.scalarParabolicCurrent Q tx*(β tx.1*deriv χ tx.2) ∂activePriceMeasure d.T d.L)+
      β 0*(∫ x in Icc 0 d.L, d.r x*χ x)=0 := by
  let R := fun tx => d.a tx*Q tx+partialY d.a tx*d.weakDensity tx
  have hR := scalar_periodic_weak_product d.T d.L _ Q d.a hQ d.smooth_a d.periodic_a
  let P : ScalarPeriodicKernel d.L := ⟨χ,hχ,hp⟩
  have hχ' := P.derivative.smooth
  have hχ'' := P.derivative.derivative.smooth
  have i₁ := scalar_periodic_product_integrable d.T d.L
    (fun tx => d.a tx*d.weakDensity tx) (fun tx => β tx.1*deriv (deriv χ) tx.2)
    hR.1 ((hβ.continuous.comp continuous_fst).mul (hχ''.continuous.comp continuous_snd))
  have i₂ := scalar_periodic_product_integrable d.T d.L
    (fun tx => d.a tx*d.weakDensity tx) (fun tx => β tx.1*deriv χ tx.2)
    hR.1 ((hβ.continuous.comp continuous_fst).mul (hχ'.continuous.comp continuous_snd))
  have i₃ := scalar_periodic_product_integrable d.T d.L R
    (fun tx => β tx.1*deriv χ tx.2)
    hR.2.1 ((hβ.continuous.comp continuous_fst).mul (hχ'.continuous.comp continuous_snd))
  let φ := scalarTensorTest d.L β (deriv χ) hβ hχ' P.derivative.periodic
  have hw := hR.2.2 φ
  have hdφ (tx : ℝ × ℝ) : scalarPeriodicDerivative d.L φ tx=β tx.1*deriv (deriv χ) tx.2 :=
    scalarTensorTest_derivative d.L β (deriv χ) hβ hχ' P.derivative.periodic tx
  simp_rw [hdφ] at hw
  change (∫ tx, R tx*(β tx.1*deriv χ tx.2) ∂activePriceMeasure d.T d.L)=
    -(∫ tx, (d.a tx*d.weakDensity tx)*(β tx.1*deriv (deriv χ) tx.2)
      ∂activePriceMeasure d.T d.L) at hw
  have he := d.weakDensity_equation χ hχ hp β (deriv β) B hLip
    (contDiff_infty_iff_deriv.mp hβ).2.continuous
    (fun t => (hβ.differentiable (by simp) t).hasDerivAt) hT
  have hgen : (∫ tx, d.weakDensity tx*(β tx.1*(d.a tx/2*
      (deriv (deriv χ) tx.2-deriv χ tx.2))) ∂activePriceMeasure d.T d.L)=
      ((∫ tx, (d.a tx*d.weakDensity tx)*(β tx.1*deriv (deriv χ) tx.2)
        ∂activePriceMeasure d.T d.L)-
       (∫ tx, (d.a tx*d.weakDensity tx)*(β tx.1*deriv χ tx.2)
        ∂activePriceMeasure d.T d.L))/2 := by
    rw [← integral_sub i₁ i₂,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by ring)
  have hcur : (∫ tx, d.scalarParabolicCurrent Q tx*(β tx.1*deriv χ tx.2)
      ∂activePriceMeasure d.T d.L)=
      ((∫ tx, R tx*(β tx.1*deriv χ tx.2) ∂activePriceMeasure d.T d.L)+
       (∫ tx, (d.a tx*d.weakDensity tx)*(β tx.1*deriv χ tx.2)
        ∂activePriceMeasure d.T d.L))/2 := by
    rw [← integral_add i₃ i₂,← integral_div]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by dsimp [scalarParabolicCurrent,R]; ring)
  rw [hgen] at he
  rw [hcur,hw]
  linarith

/-- The divergence-form current is genuinely in L2 for a derivative chosen
by the actual H1 construction. No integrability of the current is assumed. -/
theorem weakDensity_variational_regular (d : SmoothPeriodicScalarInput) :
    ∃ Q : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L d.weakDensity Q ∧
      Integrable (fun tx => (d.weakDensity tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (Q tx)^2) (activePriceMeasure d.T d.L) ∧
      Integrable (d.scalarParabolicCurrent Q) (activePriceMeasure d.T d.L) ∧
      Integrable (fun tx => (d.scalarParabolicCurrent Q tx)^2) (activePriceMeasure d.T d.L) := by
  obtain ⟨Q,hQ,hR,hq2,hQ2,haq2,hR2⟩ := d.weakDensity_and_flux_H1
  have hsum := integrable_square_add hR.2.1.aestronglyMeasurable hR.1.aestronglyMeasurable hR2 haq2
  have hi := (hR.2.1.add hR.1).div_const 2
  refine ⟨Q,hQ,hq2,hQ2,hi,?_⟩
  simpa only [scalarParabolicCurrent,div_pow] using hsum.div_const ((2:ℝ)^2)

end SmoothPeriodicScalarInput
end
end LSV
