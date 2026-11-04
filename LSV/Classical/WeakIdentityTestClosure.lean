import LSV.WeakIdentityTestClosure
import LSV.Classical.ActualWeakScalarLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Closure of the genuine limiting weak identity under uniform approximation
of its ACTUAL spatial generator weights and test values. This lemma requires
the approximation explicitly; it does not claim C0 Fourier density implies C2
density, and adds no approximation premise to the LSV coefficient data. -/
theorem actual_weak_identity_test_closure (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (β β' : ℝ → ℝ)
    (hβ : Continuous β) (hβ' : Continuous β')
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (φn : ℕ → ℝ × ℝ → ℝ) (hφn : ∀ n, ContDiff ℝ ∞ (φn n))
    (ε : ℕ → ℝ) (hε : ∀ n, 0 ≤ ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (herr : ∀ n z, z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly →
      |φn n z-φ z| ≤ ε n)
    (hgenerr : ∀ n i z, z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly →
      |generatorTestWeights (fun _ => 1) (φn n) i (0,z) -
        generatorTestWeights (fun _ => 1) φ i (0,z)| ≤ ε n)
    (heq : ∀ n,
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * φn n (w.1.2,w.2) *
        g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, g.limitGeneratorKernel L.density β (φn n) w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (φn n) = 0) :
    (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1 * φ (w.1.2,w.2) *
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    (∫ w, g.limitGeneratorKernel L.density β φ w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
    β 0 * densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ = 0 := by
  let μ := activeJointMeasure g.T g.initial.Lx g.initial.Ly
  have hμ := active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly
  obtain ⟨B,hB,hBb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    (fun w => β w.1) (hβ.comp continuous_fst)
  obtain ⟨D,hD,hDb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    (fun w => β' w.1) (hβ'.comp continuous_fst)
  have hTime : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μ, |β w.1.1| ≤ B ∧ |β' w.1.1| ≤ D := by
    filter_upwards [hμ] with w hw
    exact ⟨hBb (w.1.1,(w.1.2,w.2)) ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩,hDb (w.1.1,(w.1.2,w.2)) ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩⟩
  have hfield (i : Fin 4) : Integrable (g.limitGeneratorFluxes L.density i) μ := by
    have hh := S.remaining_generator_flux_L1_limits hg L
    have hm := (S.associated_mixed_flux_L1_tendsto hg L.index L.strict_index L.density
      L.strong L.nonnegative L.support).1
    fin_cases i
    · exact hh.1.1
    · exact hm
    · exact hh.2.1.1
    · exact hh.2.2.1
  have hgconv (i : Fin 4) :
      Integrable (fun w : (ℝ × ℝ) × ℝ => generatorTestWeights β φ i
        (w.1.1,(w.1.2,w.2))*g.limitGeneratorFluxes L.density i w) μ ∧
      (∀ n, Integrable (fun w : (ℝ × ℝ) × ℝ => generatorTestWeights β (φn n) i
        (w.1.1,(w.1.2,w.2))*g.limitGeneratorFluxes L.density i w) μ) ∧
      Tendsto (fun n => ∫ w : (ℝ × ℝ) × ℝ, generatorTestWeights β (φn n) i
        (w.1.1,(w.1.2,w.2))*g.limitGeneratorFluxes L.density i w ∂μ) atTop
        (𝓝 (∫ w : (ℝ × ℝ) × ℝ, generatorTestWeights β φ i
          (w.1.1,(w.1.2,w.2))*g.limitGeneratorFluxes L.density i w ∂μ)) := by
    let F : ℝ × (ℝ × ℝ) → ℝ := generatorTestWeights β φ i
    let Fn : ℕ → ℝ × (ℝ × ℝ) → ℝ := fun n => generatorTestWeights β (φn n) i
    obtain ⟨C,hC,hCb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F
      (generatorTestWeights_continuous β hβ φ hφ i)
    have hb : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μ, |F (w.1.1,(w.1.2,w.2))| ≤ C := by
      filter_upwards [hμ] with w hw
      exact hCb (w.1.1,(w.1.2,w.2)) ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩
    have he n : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂μ,
        |Fn n (w.1.1,(w.1.2,w.2))-F (w.1.1,(w.1.2,w.2))| ≤ B*ε n := by
      filter_upwards [hμ,hTime] with w hw ht
      have hx := hgenerr n i (w.1.2,w.2) hw.2
      have hid (f : ℝ × ℝ → ℝ) : generatorTestWeights β f i (w.1.1,(w.1.2,w.2)) =
          β w.1.1*generatorTestWeights (fun _ => 1) f i (0,(w.1.2,w.2)) := by
        fin_cases i <;> simp [generatorTestWeights]
      change |generatorTestWeights β (φn n) i (w.1.1,(w.1.2,w.2))-
        generatorTestWeights β φ i (w.1.1,(w.1.2,w.2))| ≤ _
      rw [hid,hid,← mul_sub,abs_mul]
      exact mul_le_mul ht.1 hx (abs_nonneg _) hB
    exact uniform_weighted_tests_integral μ (g.limitGeneratorFluxes L.density i)
      (fun w => F (w.1.1,(w.1.2,w.2)))
      (fun n w => Fn n (w.1.1,(w.1.2,w.2))) (hfield i)
      ((generatorTestWeights_continuous β hβ φ hφ i).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
      (fun n => ((generatorTestWeights_continuous β hβ (φn n) (hφn n) i).comp
        (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable)
      C hb (fun n => B*ε n) (fun n => mul_nonneg hB (hε n)) he
      (by simpa only [mul_zero] using hε0.const_mul B)
  have hG := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => (hgconv i).2.2)
  have hGn n := integral_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => (hgconv i).2.1 n)
  have hGl := integral_finsetSum (Finset.univ : Finset (Fin 4)) (fun i _ => (hgconv i).1)
  simp_rw [← hGn,← hGl] at hG
  have hG' : Tendsto (fun n => ∫ w, g.limitGeneratorKernel L.density β (φn n) w ∂μ)
      atTop (𝓝 (∫ w, g.limitGeneratorKernel L.density β φ w ∂μ)) := hG
  obtain ⟨C,hC,hCb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    (fun w => β' w.1*φ w.2) ((hβ'.comp continuous_fst).mul (hφ.continuous.comp continuous_snd))
  have hd := uniform_weighted_tests_integral μ (g.limitAssociatedDensity L.density)
    (fun w => β' w.1.1*φ (w.1.2,w.2)) (fun n w => β' w.1.1*φn n (w.1.2,w.2))
    (active_cylinder_integrable g.T g.initial.Lx g.initial.Ly _ (L1.integrable_coeFn L.density))
    (((hβ'.comp continuous_fst.fst).mul
      (hφ.continuous.comp (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable)
    (fun n => ((hβ'.comp continuous_fst.fst).mul
      ((hφn n).continuous.comp (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable)
    C (hμ.mono (fun w hw => hCb (w.1.1,(w.1.2,w.2)) ⟨⟨hw.1.1.le,hw.1.2⟩,hw.2⟩))
    (fun n => D*ε n) (fun n => mul_nonneg hD (hε n))
    (fun n => by
      filter_upwards [hμ,hTime] with w hw ht
      rw [← mul_sub,abs_mul]
      exact mul_le_mul ht.2 (herr n _ hw.2) (abs_nonneg _) hD)
    (by simpa only [mul_zero] using hε0.const_mul D)
  obtain ⟨A,hA,hAb⟩ := continuous_test_rectangle_bound g.initial.Lx g.initial.Ly φ hφ.continuous
  have hi := uniform_weighted_tests_integral (rectangleMeasure g.initial.Lx g.initial.Ly)
    g.initial.p φ φn (continuous_rect_integrable g.initial.Lx g.initial.Ly
      (fun x y => g.initial.p (x,y)) g.initial.sp.continuous)
    hφ.continuous.aestronglyMeasurable (fun n => (hφn n).continuous.aestronglyMeasurable)
    A ((rectangleMeasure_ae_mem _ _).mono (fun z hz => hAb z hz)) ε hε
    (fun n => (rectangleMeasure_ae_mem _ _).mono (fun z hz => herr n z hz)) hε0
  have hinit : Tendsto (fun n => densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (φn n))
      atTop (𝓝 (densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ)) := by
    have he f (hf : Continuous f) : densityTestPairing g.initial.Lx g.initial.Ly g.initial.p f =
        ∫ z, f z*g.initial.p z ∂rectangleMeasure g.initial.Lx g.initial.Ly := by
      unfold densityTestPairing
      rw [show (fun x y => g.initial.p (x,y)*f (x,y)) =
        (fun x y => f (x,y)*g.initial.p (x,y)) by funext x y; ring]
      exact rectIntegral_eq_product_integral _ _ _ (hf.mul g.initial.sp.continuous)
    simp_rw [he _ hφ.continuous,fun n => he _ (hφn n).continuous]
    exact hi.2.2
  have hlim := (hd.2.2.add hG').add (hinit.const_mul (β 0))
  have he : (fun n =>
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φn n (w.1.2,w.2)*g.limitAssociatedDensity L.density w ∂μ) +
      (∫ w, g.limitGeneratorKernel L.density β (φn n) w ∂μ) +
      β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p (φn n)) = fun _ => 0 :=
    funext heq
  rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds
end ClassicalSelectedFiniteDensitySequence
end
end LSV
