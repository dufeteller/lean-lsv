import LSV.MartingaleGaussianCharacteristic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Tested characteristic identities determine the law even after restricting
to an event in the past. This statement also handles events of probability zero. -/
theorem gaussian_restricted_law_of_tested_characteristic {Ω : Type*}
    (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤m0) (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ≥0)
    (htest : ∀ (θ : ℝ) (H : Ω → ℂ), StronglyMeasurable[m] H →
      ∀ C : ℝ,0≤C → (∀ ω,‖H ω‖≤C) →
      (∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω ∂μ)=
        Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ))
    (A : Set Ω) (hA : MeasurableSet[m] A) :
    (μ.restrict A).map X=μ A • gaussianReal 0 v := by
  letI : MeasurableSpace Ω := m0
  have hA0 : MeasurableSet A := hm A hA
  let H : Ω → ℂ := A.indicator (fun _ => 1)
  have hH : StronglyMeasurable[m] H := stronglyMeasurable_const.indicator hA
  have hb (ω) : ‖H ω‖≤1 := by
    dsimp [H]
    by_cases hω : ω∈A <;> simp [hω]
  have hHint : (∫ ω,H ω ∂μ)=((μ A).toReal:ℂ) := by
    rw [show H=A.indicator (fun _ => (1:ℂ)) from rfl,integral_indicator hA0]
    simp [measureReal_def]
  letI : IsFiniteMeasure (μ A • gaussianReal 0 v) := ⟨by
    simpa using measure_lt_top μ A⟩
  apply Measure.ext_of_charFun
  funext θ
  have he := htest θ H hH 1 (by norm_num) hb
  have heq : (fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω)=
      A.indicator (fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))) := by
    funext ω
    by_cases hω : ω∈A <;> simp [H,hω]
  rw [heq,integral_indicator hA0,hHint] at he
  calc
    charFun ((μ.restrict A).map X) θ =
        ∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ)) ∂μ.restrict A := by
      rw [charFun_apply_real,integral_map hX.aemeasurable (by fun_prop)]
      congr 1
      funext ω
      congr 1
      push_cast
      ring
    _ = Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*((μ A).toReal:ℂ) := he
    _ = charFun (μ A • gaussianReal 0 v) θ := by
      rw [charFun_apply,integral_smul_measure]
      change _=(μ A).toReal • charFun (gaussianReal 0 v) θ
      rw [charFun_gaussianReal]
      simp only [Complex.ofReal_zero,mul_zero,zero_mul,zero_sub,Complex.real_smul]
      have he : -((θ^2*(v:ℝ)/2:ℝ):ℂ)=-(v:ℂ)*(θ:ℂ)^2/2 := by push_cast; ring
      rw [he]
      ring

/-- The same characteristic identities yield both the Gaussian law and
independence from the entire past sigma-algebra, not only from individual
coordinates of the process. -/
theorem gaussian_independent_of_tested_characteristic {Ω : Type*}
    (m : MeasurableSpace Ω) [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m≤m0) (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ≥0)
    (htest : ∀ (θ : ℝ) (H : Ω → ℂ), StronglyMeasurable[m] H →
      ∀ C : ℝ,0≤C → (∀ ω,‖H ω‖≤C) →
      (∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω ∂μ)=
        Complex.exp (-((θ^2*(v:ℝ)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ)) :
    HasLaw X (gaussianReal 0 v) μ ∧
      Indep m (MeasurableSpace.comap X (inferInstance : MeasurableSpace ℝ)) μ := by
  letI : MeasurableSpace Ω := m0
  have hr := gaussian_restricted_law_of_tested_characteristic m μ hm X hX v htest
  have hlaw : μ.map X=gaussianReal 0 v := by
    simpa using hr univ MeasurableSet.univ
  refine ⟨⟨hX.aemeasurable,hlaw⟩,?_⟩
  apply (Indep_iff _ _ μ).mpr
  intro A B hA hB
  obtain ⟨D,hD,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hB
  have he := congrArg (fun ν : Measure ℝ => ν D) (hr A hA)
  rw [Measure.map_apply hX hD,Measure.restrict_apply (hX hD),Measure.smul_apply] at he
  have hp : μ (X ⁻¹' D)=gaussianReal 0 v D := by rw [← hlaw,Measure.map_apply hX hD]
  simpa only [inter_comm,smul_eq_mul,hp] using he

end
end LSV
