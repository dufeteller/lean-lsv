import LSV.ScalarPeriodicWeakDerivative

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem weakDensity_joint_pairing (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ ty, d.weakDensity ty*F ty ∂activePriceMeasure d.T d.L)=
      ∫ w : (ℝ × ℝ) × ℝ,
        d.selectedLimit.density (w.1.1,(w.1.2,w.2))*F (w.1.1,w.2)
        ∂activeJointMeasure d.T 1 d.L := by
  rw [d.weakDensity_test_integral F hF]
  exact (measurePreserving_prodAssoc (activeTimeMeasure d.T)
    (volume.restrict (Icc (0:ℝ) 1)) (volume.restrict (Icc 0 d.L))).integral_comp'
      (fun w => d.selectedLimit.density w*F (w.1,w.2.2)) |>.symm

theorem scalar_density_generator_identity (d : SmoothPeriodicScalarInput)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (β : ℝ → ℝ) (w : (ℝ × ℝ) × ℝ) :
    d.auxiliaryCurve.limitGeneratorKernel d.selectedLimit.density β (fun z => χ z.2) w=
      d.selectedLimit.density (w.1.1,(w.1.2,w.2))*
        (β w.1.1*(d.a (w.1.1,w.2)/2*(deriv (deriv χ) w.2-deriv χ w.2))) := by
  have hd := (contDiff_infty_iff_deriv.mp hχ).2
  simp only [SmoothPeriodicScalarCurve.limitGeneratorKernel,SmoothPeriodicScalarCurve.limitGeneratorFluxes,
    generatorTestWeights,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
  rw [partialX_factor_test χ hχ,partialY_factor_test χ hχ]
  have hx : partialX (fun _ : ℝ × ℝ => (0:ℝ))=(fun _ => 0) := by funext z; simp [partialX]
  have hy : partialY (fun _ : ℝ × ℝ => (0:ℝ))=(fun _ => 0) := by funext z; simp [partialY]
  rw [hx,hy,partialY_factor_test (deriv χ) hd]
  simp only [sub_zero,zero_div,mul_zero,zero_mul,zero_add]
  change β w.1.1*(deriv (deriv χ) w.2/2)*
    ((Real.sqrt (d.a (w.1.1,w.2)))^2*d.selectedLimit.density (w.1.1,(w.1.2,w.2)))+
    β w.1.1*deriv χ w.2*((-d.a (w.1.1,w.2)/2)*d.selectedLimit.density (w.1.1,(w.1.2,w.2)))=_
  rw [Real.sq_sqrt (d.positive_a _).le]
  ring

/-- The actual marginal density solves the scalar Fokker--Planck equation
q_t=(∂²+∂)(a q)/2, with the primitive initial datum r. All smooth periodic
spatial tests are allowed, with no regularity assumption on q itself. -/
theorem weakDensity_equation (d : SmoothPeriodicScalarInput)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hp : Function.Periodic χ d.L)
    (β β' : ℝ → ℝ) (K : NNReal) (hβ : LipschitzWith K β) (hβ' : Continuous β')
    (hd : ∀ t, HasDerivAt β (β' t) t) (hT : β d.T=0) :
    (∫ ty, d.weakDensity ty*(β' ty.1*χ ty.2) ∂activePriceMeasure d.T d.L)+
      (∫ ty, d.weakDensity ty*(β ty.1*(d.a ty/2*(deriv (deriv χ) ty.2-deriv χ ty.2)))
        ∂activePriceMeasure d.T d.L)+
      β 0*(∫ y in Icc 0 d.L, d.r y*χ y)=0 := by
  have hφ : ContDiff ℝ ∞ (fun z : ℝ × ℝ => χ z.2) := hχ.comp contDiff_snd
  have hper : PeriodicXY (fun z : ℝ × ℝ => χ z.2) 1 d.L :=
    ⟨fun _ _ => rfl,fun _ => hp⟩
  have he := d.selectedSequence.actual_weak_identity_smooth_periodic d.auxiliaryProfile
    d.selectedLimit _ hφ hper β β' K hβ hβ' hd hT
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have hχ'' := (contDiff_infty_iff_deriv.mp hχ').2
  rw [d.weakDensity_joint_pairing (fun ty => β' ty.1*χ ty.2) ((hβ'.comp continuous_fst).mul (hχ.continuous.comp continuous_snd)),
    d.weakDensity_joint_pairing (fun ty => β ty.1*(d.a ty/2*(deriv (deriv χ) ty.2-deriv χ ty.2))) ((hβ.continuous.comp continuous_fst).mul
      ((d.smooth_a.continuous.div_const 2).mul
        ((hχ''.continuous.comp continuous_snd).sub (hχ'.continuous.comp continuous_snd))))]
  simp_rw [d.scalar_density_generator_identity χ hχ β] at he
  have hini : densityTestPairing d.auxiliaryCurve.initial.Lx d.auxiliaryCurve.initial.Ly
      d.auxiliaryCurve.initial.p (fun z => χ z.2)=∫ y in Icc 0 d.L, d.r y*χ y := by
    change (∫ x in Icc (0:ℝ) 1, ∫ y in Icc 0 d.L, d.r y*χ y)=_
    simp
  rw [hini] at he
  convert he using 1
  congr 2
  apply integral_congr_ae
  exact ae_of_all _ (fun w => by
    change d.selectedLimit.density (w.1.1,(w.1.2,w.2))*(β' w.1.1*χ w.2)=
      β' w.1.1*χ w.2*d.selectedLimit.density (w.1.1,(w.1.2,w.2))
    ring)

end SmoothPeriodicScalarInput
end
end LSV
