import LSV.WeakTestFunctionalLinearity
import LSV.Classical.WeakIdentityTestClosure

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def weakTestFunctional (L : S.StrongDensityLimit) (β β' : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*φ (w.1.2,w.2)*g.limitAssociatedDensity L.density w
    ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
  (∫ w, g.limitGeneratorKernel L.density β φ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
  β 0*densityTestPairing g.initial.Lx g.initial.Ly g.initial.p φ

theorem limitGeneratorKernel_test_add (L : S.StrongDensityLimit) (β : ℝ → ℝ)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (w : (ℝ × ℝ) × ℝ) :
    g.limitGeneratorKernel L.density β (fun z => F z+G z) w =
      g.limitGeneratorKernel L.density β F w+g.limitGeneratorKernel L.density β G w := by
  unfold ClassicalPeriodicScalarCurve.limitGeneratorKernel
  simp_rw [generatorTestWeights_test_add β F G hF hG,add_mul,Finset.sum_add_distrib]

theorem limitGeneratorKernel_test_const_mul (L : S.StrongDensityLimit) (β : ℝ → ℝ)
    (c : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (w : (ℝ × ℝ) × ℝ) :
    g.limitGeneratorKernel L.density β (fun z => c*F z) w =
      c*g.limitGeneratorKernel L.density β F w := by
  unfold ClassicalPeriodicScalarCurve.limitGeneratorKernel
  simp_rw [generatorTestWeights_test_const_mul β c F hF,mul_assoc]
  rw [Finset.mul_sum]

theorem weakTestFunctional_add (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β β' : ℝ → ℝ) (hβ : Continuous β) (hβ' : Continuous β')
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    S.weakTestFunctional L β β' (fun z => F z+G z) =
      S.weakTestFunctional L β β' F+S.weakTestFunctional L β β' G := by
  have hFi := (S.actual_density_test_pairing_tendsto L β' hβ' F hF.continuous).2.1
  have hGi := (S.actual_density_test_pairing_tendsto L β' hβ' G hG.continuous).2.1
  have hFG : (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*(F (w.1.2,w.2)+G (w.1.2,w.2))*
      g.limitAssociatedDensity L.density w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) =
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*F (w.1.2,w.2)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w : (ℝ × ℝ) × ℝ, β' w.1.1*G (w.1.2,w.2)*g.limitAssociatedDensity L.density w
        ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    rw [← integral_add hFi hGi]
    apply integral_congr_ae
    exact ae_of_all _ (fun w => by ring)
  have hKFi := (S.actual_generator_pairing_tendsto hg L β hβ F hF).2.1
  have hKGi := (S.actual_generator_pairing_tendsto hg L β hβ G hG).2.1
  have hK : (∫ w, g.limitGeneratorKernel L.density β (fun z => F z+G z) w
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) =
      (∫ w, g.limitGeneratorKernel L.density β F w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) +
      (∫ w, g.limitGeneratorKernel L.density β G w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) := by
    simp_rw [S.limitGeneratorKernel_test_add L β F G hF hG]
    exact integral_add hKFi hKGi
  unfold weakTestFunctional
  rw [hFG,hK,densityTestPairing_add _ _ _ F G g.initial.sp.continuous hF.continuous hG.continuous]
  ring

theorem weakTestFunctional_const_mul (L : S.StrongDensityLimit) (β β' : ℝ → ℝ)
    (c : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    S.weakTestFunctional L β β' (fun z => c*F z) = c*S.weakTestFunctional L β β' F := by
  unfold weakTestFunctional
  have he (w : (ℝ × ℝ) × ℝ) : β' w.1.1*(c*F (w.1.2,w.2))*g.limitAssociatedDensity L.density w =
      c*(β' w.1.1*F (w.1.2,w.2)*g.limitAssociatedDensity L.density w) := by ring
  simp_rw [he,S.limitGeneratorKernel_test_const_mul L β c F hF]
  rw [integral_const_mul,integral_const_mul,densityTestPairing_const_mul]
  ring

theorem weakTestFunctional_finset_sum (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (β β' : ℝ → ℝ) (hβ : Continuous β) (hβ' : Continuous β')
    {ι : Type*} (I : Finset ι) (F : ι → ℝ × ℝ → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i)) :
    S.weakTestFunctional L β β' (fun z => ∑ i ∈ I, F i z) =
      ∑ i ∈ I, S.weakTestFunctional L β β' (F i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hh := S.weakTestFunctional_const_mul L β β' 0 (fun _ => 0) contDiff_const
    simpa using hh
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    rw [S.weakTestFunctional_add hg L β β' hβ hβ' (F i) (fun z => ∑ j ∈ I, F j z)
      (hF i) (ContDiff.sum (fun j _ => hF j)),ih]
end ClassicalSelectedFiniteDensitySequence
end
end LSV
