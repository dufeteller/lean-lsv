import LSV.MartingaleCharacteristicMoments
import LSV.CharacteristicTaylorBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- A single characteristic-function step, tested against any bounded
complex observation in the past. Conditional mean and variance are the
only distributional inputs: Gaussianity and independence are not assumed. -/
theorem characteristic_step_of_conditional_moments {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤m0)
    (X : Ω → ℝ) (hX : MemLp X 2 μ) (h4 : Integrable (fun ω => (X ω)^4) μ)
    (δ θ A B : ℝ) (h2b : (∫ ω,(X ω)^2 ∂μ)≤A) (h4b : (∫ ω,(X ω)^4 ∂μ)≤B)
    (hz : condExp m μ X=ᵐ[μ] (fun _ => 0))
    (hq : condExp m μ (fun ω => (X ω)^2-δ)=ᵐ[μ] (fun _ => 0))
    (H : Ω → ℂ) (hH : StronglyMeasurable[m] H)
    (C : ℝ) (hC : 0≤C) (hb : ∀ ω,‖H ω‖≤C) :
    ‖(∫ ω,Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω ∂μ)-
      (1-(θ:ℂ)^2*δ/2)*(∫ ω,H ω ∂μ)‖≤
        4*C*|θ|^3*(Real.sqrt A*Real.sqrt B) := by
  letI : MeasurableSpace Ω := m0
  let F := fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))*H ω
  let L := fun ω => (X ω:ℂ)*H ω
  let Q := fun ω => ((X ω)^2-δ:ℝ)*H ω
  let R := fun ω => (Complex.exp (Complex.I*(θ*X ω:ℝ))-
    (1+Complex.I*(θ*X ω:ℝ)-((θ*X ω:ℝ):ℂ)^2/2))*H ω
  let c := 4*C*|θ|^3
  have hc : 0≤c := by dsimp [c]; positivity
  have hH0 : AEStronglyMeasurable H μ := (hH.mono hm).aestronglyMeasurable
  have hXi := hX.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hHintegral : Integrable H μ := (integrable_const C).mono' hH0 (ae_of_all _ hb)
  have hL : Integrable L μ := integrable_complex_bounded_real_mul μ H X hH0 hXi C hb
  have hQ : Integrable Q μ := integrable_complex_bounded_real_mul μ H _ hH0
    (hX.integrable_sq.sub (integrable_const δ)) C hb
  have hL0 : (∫ ω,L ω ∂μ)=0 := integral_complex_observation_zero_of_condExp μ m hm H X hH hXi C hb hz
  have hQ0 : (∫ ω,Q ω ∂μ)=0 := integral_complex_observation_zero_of_condExp μ m hm H _ hH
    (hX.integrable_sq.sub (integrable_const δ)) C hb hq
  have h3 := integral_abs_cube_le_moments μ X hX h4 A B h2b h4b
  have hxm : AEStronglyMeasurable (fun ω => ((θ*X ω:ℝ):ℂ)) μ := Complex.continuous_ofReal.comp_aestronglyMeasurable (hX.aestronglyMeasurable.const_mul θ)
  have hexp : AEStronglyMeasurable (fun ω => Complex.exp (Complex.I*(θ*X ω:ℝ))) μ := Complex.continuous_exp.comp_aestronglyMeasurable (hxm.const_mul Complex.I)
  have hFm : AEStronglyMeasurable F μ := hexp.mul hH0
  have hRm : AEStronglyMeasurable R μ := by
    have hh := (hexp.sub (((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω => (1:ℂ)) μ).add (hxm.const_mul Complex.I)).sub
      ((hxm.pow 2).mul_const ((2:ℂ)⁻¹)))).mul hH0
    change AEStronglyMeasurable (fun ω => (Complex.exp (Complex.I*(θ*X ω:ℝ))-
      (1+Complex.I*(θ*X ω:ℝ)-((θ*X ω:ℝ):ℂ)^2*(2:ℂ)⁻¹))*H ω) μ at hh
    simpa only [R,div_eq_mul_inv] using hh
  have hRb (ω) : ‖R ω‖≤c*|X ω|^3 := by
    dsimp only [R]
    rw [norm_mul]
    have hh := mul_le_mul (characteristic_exp_quadratic_remainder (θ*X ω)) (hb ω)
      (norm_nonneg _) (by positivity)
    apply hh.trans_eq
    dsimp [c]
    rw [abs_mul,mul_pow]
    ring
  have hR : Integrable R μ := (h3.1.const_mul c).mono' hRm (ae_of_all _ hRb)
  have hF : Integrable F μ := by
    apply (integrable_const C).mono' hFm
    exact ae_of_all _ (fun ω => by
      dsimp only [F]
      rw [norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
      exact hb ω)
  have he : (fun ω => F ω-(1-(θ:ℂ)^2*δ/2)*H ω)=
      (fun ω => R ω+(Complex.I*θ)*L ω-((θ:ℂ)^2/2)*Q ω) := by
    funext ω
    dsimp [F,R,L,Q]
    push_cast
    ring
  have hRL : Integrable (fun ω => R ω+(Complex.I*θ)*L ω) μ := hR.add (hL.const_mul _)
  have heint : (∫ ω,F ω ∂μ)-(1-(θ:ℂ)^2*δ/2)*(∫ ω,H ω ∂μ)=∫ ω,R ω ∂μ := by
    rw [← integral_const_mul,← integral_sub hF (hHintegral.const_mul _),he,
      integral_sub hRL (hQ.const_mul ((θ:ℂ)^2/2)),
      integral_add hR (hL.const_mul (Complex.I*θ)),integral_const_mul,integral_const_mul,hL0,hQ0]
    simp
  change ‖(∫ ω,F ω ∂μ)-(1-(θ:ℂ)^2*δ/2)*(∫ ω,H ω ∂μ)‖≤c*(Real.sqrt A*Real.sqrt B)
  rw [heint]
  apply (norm_integral_le_integral_norm _).trans
  have h := integral_mono hR.norm (h3.1.const_mul c) hRb
  rw [integral_const_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left h3.2 hc)

/-- Application of the characteristic-function step to a continuous-time
martingale with deterministic quadratic compensator and a fourth-moment
increment budget. The budget is derived for the actual scalar I separately. -/
theorem martingale_unit_bracket_characteristic_step {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (u : ι → ℝ) (hQ : Martingale (fun t ω => (M t ω)^2-u t) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ) (s t : ι) (hst : s≤t)
    (K θ : ℝ) (h4 : Integrable (fun ω => (M t ω-M s ω)^4) μ)
    (h4b : (∫ ω,(M t ω-M s ω)^4 ∂μ)≤K*(u t-u s)^2)
    (H : Ω → ℂ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hC : 0≤C) (hb : ∀ ω,‖H ω‖≤C) :
    ‖(∫ ω,Complex.exp (Complex.I*(θ*(M t ω-M s ω):ℝ))*H ω ∂μ)-
      (1-(θ:ℂ)^2*(u t-u s)/2)*(∫ ω,H ω ∂μ)‖≤
        4*C*|θ|^3*(Real.sqrt (u t-u s)*Real.sqrt (K*(u t-u s)^2)) := by
  have h2 := (martingale_unit_bracket_increment_second_moment μ ℱ M hM u hQ hM2 s t hst).le
  simpa only [Complex.ofReal_sub] using characteristic_step_of_conditional_moments μ (ℱ s) (ℱ.le s)
    (fun ω => M t ω-M s ω) ((hM2 t).sub (hM2 s)) h4 (u t-u s) θ (u t-u s)
    (K*(u t-u s)^2) h2 h4b
    (martingale_increment_condExp_zero μ ℱ M hM s t hst)
    (martingale_quadratic_increment_condExp_zero μ ℱ M (fun t _ => u t) hM hQ hM2 s t hst)
    H hH C hC hb

end
end LSV
