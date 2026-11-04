import LSV.PeriodicGaussianTestIdentity
import LSV.GeneralInitialGaussian

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Unfold both Gaussian factors against a joint test. The test is not
assumed to factorise, so the result identifies the full joint law. -/
theorem periodicGaussian_product_test (Lx Ly ε cx cy : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hp : PeriodicXY F Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*
      periodicGaussian Lx ε (x-cx)*periodicGaussian Ly ε (y-cy))=
    ∫ z, F (cx+Real.sqrt ε*z.1,cy+Real.sqrt ε*z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  obtain ⟨C,hC,hb⟩ := continuous_periodic_global_bound Lx Ly hx hy F hF hp
  obtain ⟨K,hK,hk⟩ := continuous_periodic_global_bound Lx Lx hx hx
    (fun z : ℝ × ℝ => periodicGaussian Lx ε z.1)
    ((periodicGaussian_smooth Lx ε hx he).continuous.comp continuous_fst)
    ⟨fun _ => periodicGaussian_periodic Lx ε hx,fun _ _ => rfl⟩
  have hi : Integrable (fun w : ℝ × ℝ =>
      F (w.1,cy+Real.sqrt ε*w.2)*periodicGaussian Lx ε (w.1-cx))
      ((volume.restrict (Icc 0 Lx)).prod (gaussianReal 0 1)) := by
    apply (integrable_const (C*K)).mono' (hF.comp (by fun_prop) |>.mul
      ((periodicGaussian_smooth Lx ε hx he).continuous.comp (by fun_prop))).aestronglyMeasurable
    exact ae_of_all _ (fun w => by
      change |F (w.1,cy+Real.sqrt ε*w.2)*periodicGaussian Lx ε (w.1-cx)| ≤ C*K
      rw [abs_mul]
      exact mul_le_mul (hb _) (hk (w.1-cx,0)) (abs_nonneg _) hC)
  have hiNoise : Integrable (fun w : ℝ × ℝ =>
      F (cx+Real.sqrt ε*w.1,cy+Real.sqrt ε*w.2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    exact (integrable_const C).mono' (hF.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ (fun w => hb _))
  calc
    _ = ∫ x in Icc 0 Lx, periodicGaussian Lx ε (x-cx)*
        (∫ y in Icc 0 Ly, F (x,y)*periodicGaussian Ly ε (y-cy)) := by
      unfold rectIntegral
      apply integral_congr_ae
      filter_upwards [] with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ (fun y => by dsimp only; ring)
    _ = ∫ x in Icc 0 Lx, periodicGaussian Lx ε (x-cx)*
        (∫ v, F (x,cy+Real.sqrt ε*v) ∂gaussianReal 0 1) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [periodicGaussian_test_standard Ly ε cy hy he (fun y => F (x,y))
        (hF.comp (by fun_prop)) (hp.2 x)]
    _ = ∫ x in Icc 0 Lx, ∫ v, F (x,cy+Real.sqrt ε*v)*
        periodicGaussian Lx ε (x-cx) ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_mul_const, mul_comm]
    _ = ∫ v, (∫ x in Icc 0 Lx, F (x,cy+Real.sqrt ε*v)*
        periodicGaussian Lx ε (x-cx)) ∂gaussianReal 0 1 := integral_integral_swap hi
    _ = ∫ v, ∫ u, F (cx+Real.sqrt ε*u,cy+Real.sqrt ε*v)
        ∂gaussianReal 0 1 ∂gaussianReal 0 1 := by
      apply integral_congr_ae
      filter_upwards [] with v
      exact periodicGaussian_test_standard Lx ε cx hx he _ (hF.comp (by fun_prop)) (hp.1 _)
    _ = _ := (integral_prod_symm _ hiNoise).symm

/-- Equality of all joint periodic test integrals for the concrete initial
density and the Gaussian-perturbed original law. No independence of the
original coordinates, density, or moment of that law is needed. -/
theorem gaussianInitialDensity_test (Lx Ly ε : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (hp : PeriodicXY F Lx Ly) :
    (∫ z, gaussianInitialDensity Lx Ly ε hx hy he μ₀ z*F z ∂rectangleMeasure Lx Ly)=
    ∫ u, ∫ z, F (u.1+Lx/2+Real.sqrt ε*z.1,u.2+Ly/2+Real.sqrt ε*z.2)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) ∂(μ₀ : Measure (ℝ × ℝ)) := by
  let K := initialGaussianKernel Lx Ly ε hx hy he
  obtain ⟨C,hC,hb⟩ := continuous_periodic_global_bound Lx Ly hx hy F hF hp
  obtain ⟨B,hB,hk⟩ := K.bounded hx hy
  have hi : Integrable (fun w : (ℝ × ℝ) × (ℝ × ℝ) => K.value (w.1-w.2)*F w.1)
      ((rectangleMeasure Lx Ly).prod (μ₀ : Measure (ℝ × ℝ))) := by
    apply (integrable_const (B*C)).mono'
      ((K.smooth.continuous.comp (by fun_prop)).mul (hF.comp continuous_fst)).aestronglyMeasurable
    exact ae_of_all _ (fun w => by
      change ‖K.value (w.1-w.2)*F w.1‖ ≤ B*C
      rw [norm_mul]
      exact mul_le_mul (hk _) (hb _) (norm_nonneg _) hB)
  change (∫ z, (∫ u, K.value (z-u) ∂(μ₀ : Measure (ℝ × ℝ)))*F z ∂rectangleMeasure Lx Ly)=_
  simp_rw [← integral_mul_const]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with u
  have hcont : Continuous (fun z => K.value (z-u)*F z) :=
    (K.smooth.continuous.comp (by fun_prop)).mul hF
  change (∫ z, K.value (z-u)*F z ∂(volume.restrict (Icc 0 Lx)).prod
    (volume.restrict (Icc 0 Ly)))=_
  rw [← rectIntegral_eq_product_integral Lx Ly _ hcont]
  have hform : (fun x y => K.value ((x,y)-u)*F (x,y))=
      (fun x y => F (x,y)*periodicGaussian Lx ε (x-(u.1+Lx/2))*
        periodicGaussian Ly ε (y-(u.2+Ly/2))) := by
    funext x y
    dsimp [K,initialGaussianKernel]
    rw [show x-u.1-Lx/2=x-(u.1+Lx/2) by ring,
      show y-u.2-Ly/2=y-(u.2+Ly/2) by ring]
    ring
  rw [hform]
  exact periodicGaussian_product_test Lx Ly ε (u.1+Lx/2) (u.2+Ly/2) hx hy he F hF hp


/-- Equality of measures, not merely an equality of the two marginals.
This discharges the initial-law identification previously supplied to the
uniform Gaussian estimate. -/
theorem gaussianInitialDensity_torusLaw (Lx Ly ε : ℝ)
    (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    Measure.map (normalizedTorusPoint Lx Ly)
      ((rectangleMeasure Lx Ly).withDensity
        (fun z => ENNReal.ofReal (gaussianInitialDensity Lx Ly ε hx hy he μ₀ z)))=
      gaussianMollifiedTorusLaw Lx Ly ε μ₀ := by
  let p := gaussianInitialDensity Lx Ly ε hx hy he μ₀
  have hc : Continuous p := (gaussianInitialDensity_smooth Lx Ly ε hx hy he μ₀).continuous
  haveI : IsProbabilityMeasure ((rectangleMeasure Lx Ly).withDensity
      (fun z => ENNReal.ofReal (p z))) := by
    apply withDensity_probability _ _ (continuous_rect_integrable Lx Ly (fun x y => p (x,y)) hc)
      (ae_of_all _ (fun z => (gaussianInitialDensity_positive Lx Ly ε hx hy he μ₀ z).le))
    exact (rectIntegral_eq_product_integral Lx Ly p hc).symm.trans
      (gaussianInitialDensity_mass Lx Ly ε hx hy he μ₀)
  haveI : IsProbabilityMeasure (gaussianMollifiedTorusLaw Lx Ly ε μ₀) := by
    unfold gaussianMollifiedTorusLaw
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hF : Continuous (fun z => f (normalizedTorusPoint Lx Ly z)) :=
    f.continuous.comp (normalizedTorusPoint_continuous _ _)
  rw [integral_map_of_stronglyMeasurable (normalizedTorusPoint_continuous _ _).measurable
      f.continuous.stronglyMeasurable,
    integral_withDensity_ofReal _ _ hc.aemeasurable
      (ae_of_all _ (fun z => (gaussianInitialDensity_positive Lx Ly ε hx hy he μ₀ z).le)),
    gaussianInitialDensity_test Lx Ly ε hx hy he μ₀ _ hF
      (normalized_torus_test_periodic Lx Ly hx hy f.toContinuousMap)]
  let P := fun w : (ℝ × ℝ) × (ℝ × ℝ) => normalizedTorusPoint Lx Ly
    (w.1.1+Lx/2+Real.sqrt ε*w.2.1,w.1.2+Ly/2+Real.sqrt ε*w.2.2)
  have hP : Continuous P := (normalizedTorusPoint_continuous _ _).comp (by fun_prop)
  have hi : Integrable (fun w => f (P w))
      ((μ₀ : Measure (ℝ × ℝ)).prod ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
    (integrable_const ‖f‖).mono' (f.continuous.comp hP).aestronglyMeasurable
      (ae_of_all _ (fun w => f.norm_coe_le_norm _))
  change _=∫ z, f z ∂Measure.map P _
  rw [integral_map_of_stronglyMeasurable hP.measurable f.continuous.stronglyMeasurable,
    integral_prod _ hi]

/-- Once a scalar curve starts from the concrete Gaussian density, its
initial law is identified by proof rather than a supplied measure equality.
This lemma does not assert existence of that scalar curve. -/
theorem SmoothPeriodicScalarCurve.initialTorusLaw_gaussian
    (g : SmoothPeriodicScalarCurve) (ε : ℝ) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hp : g.initial.p=gaussianInitialDensity g.initial.Lx g.initial.Ly ε
      g.initial.hLx g.initial.hLy he μ₀) :
    (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      gaussianMollifiedTorusLaw g.initial.Lx g.initial.Ly ε μ₀ := by
  change Measure.map (normalizedTorusPoint g.initial.Lx g.initial.Ly)
    ((rectangleMeasure g.initial.Lx g.initial.Ly).withDensity
      (fun z => ENNReal.ofReal (g.initial.p z)))=_
  rw [hp]
  exact gaussianInitialDensity_torusLaw _ _ _ g.initial.hLx g.initial.hLy he μ₀

end
end LSV
