import LSV.MartingaleCharacteristicStep
import LSV.CharacteristicIteration

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

/-- Iteration of the tested characteristic estimate along any uniform clock
partition. The exponential multiplier has no discretization bias; the displayed
error tends to zero as the mesh does. -/
theorem martingale_unit_bracket_characteristic_partition {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (u : ι → ℝ) (hQ : Martingale (fun t ω => (M t ω)^2-u t) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (N : ℕ)
    (h : ℝ) (hh : 0≤h) (hcell : ∀ k<N,u (τ (k+1))-u (τ k)=h)
    (K θ : ℝ) (hK : 0≤K) (hsmall : θ^2*h/2≤1)
    (hfour : ∀ k<N, Integrable (fun ω => (M (τ (k+1)) ω-M (τ k) ω)^4) μ ∧
      (∫ ω,(M (τ (k+1)) ω-M (τ k) ω)^4 ∂μ)≤K*h^2)
    (H : Ω → ℂ) (hH : StronglyMeasurable[ℱ (τ 0)] H)
    (C : ℝ) (hC : 0≤C) (hb : ∀ ω,‖H ω‖≤C) :
    ‖(∫ ω,Complex.exp (Complex.I*(θ*(M (τ N) ω-M (τ 0) ω):ℝ))*H ω ∂μ)-
      Complex.exp (-((θ^2*((N:ℝ)*h)/2:ℝ):ℂ))*(∫ ω,H ω ∂μ)‖≤
        (N:ℝ)*(4*C*|θ|^3*Real.sqrt K*h*Real.sqrt h+C*(θ^2*h/2)^2) := by
  let c : ℝ := θ^2*h/2
  have hc : 0≤c := by dsimp [c]; positivity
  let a : ℂ := Complex.exp (-(c:ℂ))
  let G : ℕ → Ω → ℂ := fun k ω =>
    Complex.exp (Complex.I*(θ*(M (τ k) ω-M (τ 0) ω):ℝ))*H ω
  let F : ℕ → ℂ := fun k => ∫ ω,G k ω ∂μ
  have hGm (k) : StronglyMeasurable[ℱ (τ k)] (G k) := by
    have hmk := (hM.stronglyMeasurable (τ k)).sub
      ((hM.stronglyMeasurable (τ 0)).mono (ℱ.mono (hτ (Nat.zero_le k))))
    exact (Complex.continuous_exp.comp_stronglyMeasurable
      ((Complex.continuous_ofReal.comp_stronglyMeasurable (hmk.const_mul θ)).const_mul Complex.I)).mul
      (hH.mono (ℱ.mono (hτ (Nat.zero_le k))))
  have hGb (k ω) : ‖G k ω‖≤C := by
    dsimp [G]
    rw [norm_mul,Complex.norm_exp_I_mul_ofReal,one_mul]
    exact hb ω
  have hFb (k) : ‖F k‖≤C := by
    apply (norm_integral_le_integral_norm _).trans
    have hm : AEStronglyMeasurable (G k) μ := ((hGm k).mono (ℱ.le _)).aestronglyMeasurable
    have hi : Integrable (G k) μ := (integrable_const C).mono' hm (ae_of_all _ (hGb k))
    exact (integral_mono hi.norm (integrable_const C) (hGb k)).trans_eq (by simp)
  have hstep (k : ℕ) (hk : k<N) :
      ‖F (k+1)-a*F k‖≤4*C*|θ|^3*Real.sqrt K*h*Real.sqrt h+C*c^2 := by
    have h4 := hfour k hk
    have h4b : (∫ ω,(M (τ (k+1)) ω-M (τ k) ω)^4 ∂μ)≤
        K*(u (τ (k+1))-u (τ k))^2 := by rw [hcell k hk]; exact h4.2
    have hs := martingale_unit_bracket_characteristic_step μ ℱ M hM u hQ hM2
      (τ k) (τ (k+1)) (hτ (Nat.le_succ k)) K θ h4.1 h4b (G k) (hGm k) C hC (hGb k)
    have he (ω) :
        Complex.exp (Complex.I*(θ*(M (τ (k+1)) ω-M (τ k) ω):ℝ))*G k ω=G (k+1) ω := by
      dsimp [G]
      rw [← mul_assoc,← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [he] at hs
    have hcpx : 1-(θ:ℂ)^2*((u (τ (k+1)):ℂ)-(u (τ k):ℂ))/2=1-(c:ℂ) := by
      rw [← Complex.ofReal_sub,hcell k hk]
      dsimp [c]
      push_cast
      ring
    rw [hcpx,hcell k hk] at hs
    have hsqrt : Real.sqrt h*Real.sqrt (K*h^2)=Real.sqrt K*h*Real.sqrt h := by
      rw [Real.sqrt_mul hK,Real.sqrt_sq hh]
      ring
    rw [hsqrt] at hs
    change ‖F (k+1)-(1-(c:ℂ))*F k‖≤_ at hs
    have hd : ‖(1-(c:ℂ))-a‖≤c^2 := by
      rw [norm_sub_rev]
      exact complex_damping_error c hc hsmall
    have heq : F (k+1)-a*F k =
        (F (k+1)-(1-(c:ℂ))*F k)+((1-(c:ℂ))-a)*F k := by ring
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_mul]
    have hmul := mul_le_mul hd (hFb k) (norm_nonneg _) (sq_nonneg c)
    have hsum := add_le_add hs hmul
    convert hsum using 1 <;> ring
  have hhiter := complex_contractive_recursion F a (complex_damping_norm c hc) N
    (4*C*|θ|^3*Real.sqrt K*h*Real.sqrt h+C*c^2) (by positivity) hstep
  have hF0 : F 0=∫ ω,H ω ∂μ := by simp [F,G]
  have ha : a^N=Complex.exp (-((θ^2*((N:ℝ)*h)/2:ℝ):ℂ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [c]
    push_cast
    ring
  rw [hF0,ha] at hhiter
  exact hhiter

end
end LSV
