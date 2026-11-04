import LSV.ScalarMomentErrorBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A polynomial domination used to justify the cubic martingale term. -/
theorem cubic_mul_quartic_bound (x y : ℝ) : |x^3*y| ≤ x^4+y^4 := by
  rw [abs_mul,abs_pow]
  have hx : |x|^2=x^2 := sq_abs x
  have hy : |y|^2=y^2 := sq_abs y
  have hxx : |x|^4=x^4 := by nlinarith [sq_nonneg (x^2)]
  have hyy : |y|^4=y^4 := by nlinarith [sq_nonneg (y^2)]
  nlinarith [sq_nonneg (|x|^2-|x| * |y|),sq_nonneg (x^2-y^2),sq_nonneg (y^2)]

theorem integrable_cubic_mul_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hX4 : Integrable (fun ω => (X ω)^4) μ)
    (hY4 : Integrable (fun ω => (Y ω)^4) μ) :
    Integrable (fun ω => (X ω)^3*Y ω) μ := by
  apply (hX4.add hY4).mono' ((hX.pow 3).mul hY)
  exact ae_of_all _ (fun ω => cubic_mul_quartic_bound _ _)

/-- One-step fourth-moment estimate. The cancellation of the cubic term,
which comes from the martingale property, avoids a factor per time step. -/
theorem fourth_moment_add_zero_cubic {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hX4 : Integrable (fun ω => (X ω)^4) μ)
    (hY4 : Integrable (fun ω => (Y ω)^4) μ)
    (hz : (∫ ω,(X ω)^3*Y ω ∂μ)=0)
    (A B : ℝ) (hA : 0≤A) (hB : 0≤B)
    (hbX : (∫ ω,(X ω)^4 ∂μ)≤A) (hbY : (∫ ω,(Y ω)^4 ∂μ)≤B) :
    Integrable (fun ω => (X ω+Y ω)^4) μ ∧
      (∫ ω,(X ω+Y ω)^4 ∂μ)≤(Real.sqrt A+4*Real.sqrt B)^2 := by
  have hXs : MemLp (fun ω => (X ω)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hX.pow 2)).mpr (by simpa only [Pi.pow_apply,← pow_mul] using hX4)
  have hYs : MemLp (fun ω => (Y ω)^2) 2 μ :=
    (memLp_two_iff_integrable_sq (hY.pow 2)).mpr (by simpa only [Pi.pow_apply,← pow_mul] using hY4)
  have hxy : Integrable (fun ω => (X ω)^2*(Y ω)^2) μ := hXs.integrable_mul hYs
  have hc := integrable_cubic_mul_of_fourth μ X Y hX hY hX4 hY4
  have hi : Integrable (fun ω => (X ω+Y ω)^4) μ := by
    apply ((hX4.add hY4).const_mul 8).mono' ((hX.add hY).pow 4)
    exact ae_of_all _ (fun ω => by
      change |(X ω+Y ω)^4| ≤ 8*((X ω)^4+(Y ω)^4)
      rw [abs_of_nonneg (by positivity : 0≤(X ω+Y ω)^4)]
      exact fourth_add_bound _ _)
  refine ⟨hi,?_⟩
  have he := integral_mono_ae hi (((hX4.add (hc.const_mul 4)).add
    (hxy.const_mul 8)).add (hY4.const_mul 3)) (ae_of_all _ (fun ω => show
      (X ω+Y ω)^4 ≤ (X ω)^4+4*((X ω)^3*Y ω)+8*((X ω)^2*(Y ω)^2)+3*(Y ω)^4 by
        nlinarith [sq_nonneg (Y ω*(X ω-Y ω))]))
  simp only [Pi.add_apply] at he
  have hi1 : Integrable (fun ω => (X ω)^4+4*((X ω)^3*Y ω)) μ := hX4.add (hc.const_mul 4)
  have hi2 : Integrable (fun ω => (X ω)^4+4*((X ω)^3*Y ω)+8*((X ω)^2*(Y ω)^2)) μ := hi1.add (hxy.const_mul 8)
  rw [integral_add hi2 (hY4.const_mul 3),integral_add hi1 (hxy.const_mul 8),
    integral_add hX4 (hc.const_mul 4)] at he
  simp only [integral_const_mul,hz,mul_zero,add_zero] at he
  have hh := integral_abs_mul_le_sqrt μ (fun ω => (X ω)^2) (fun ω => (Y ω)^2) hXs hYs
  simp only [abs_pow,sq_abs,← pow_mul] at hh
  have hh' := hh.trans (mul_le_mul (Real.sqrt_le_sqrt hbX) (Real.sqrt_le_sqrt hbY)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]

/-- The cubic cancellation follows from zero conditional mean, with
integrability proved using fourth moments rather than boundedness of X. -/
theorem integral_cubic_mul_zero_of_condExp {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤m0)
    (X Y : Ω → ℝ) (hX : StronglyMeasurable[m] X)
    (hY : AEStronglyMeasurable[m0] Y μ) (hYi : Integrable Y μ)
    (hX4 : Integrable (fun ω => (X ω)^4) μ)
    (hY4 : Integrable (fun ω => (Y ω)^4) μ)
    (hz : condExp m μ Y=ᵐ[μ] (fun _ => 0)) :
    (∫ ω,(X ω)^3*Y ω ∂μ)=0 := by
  letI : MeasurableSpace Ω := m0
  have hi := integrable_cubic_mul_of_fourth μ X Y (hX.mono hm).aestronglyMeasurable hY hX4 hY4
  have hc := condExp_mul_of_stronglyMeasurable_left (hX.pow 3) hi hYi
  rw [← integral_condExp hm]
  calc
    _ = ∫ ω,(0:ℝ) ∂μ := integral_congr_ae (by
      filter_upwards [hc,hz] with ω hc hz
      change condExp m μ (fun ω => (X ω)^3*Y ω) ω=(X ω)^3*condExp m μ Y ω at hc
      rw [hc,hz,mul_zero])
    _ = 0 := integral_zero _ _

end
end LSV
