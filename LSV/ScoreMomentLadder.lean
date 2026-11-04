import LSV.RiccatiUniformEntry

open Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Constants for the moment induction. They depend on the energy constants
only, not on a horizon, an initial moment or a particular solution. -/
def scoreLadderConstant (c C : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 2*Real.exp (2*c n+3*C n)*(1+scoreLadderConstant c C n*2^n)/c n

theorem scoreLadderConstant_positive (c C : ℕ → ℝ) (hc : ∀ n, 0<c n) (n : ℕ) :
    0<scoreLadderConstant c C n := by
  induction n with
  | zero => norm_num [scoreLadderConstant]
  | succ n ih =>
    have hn := hc n
    simp only [scoreLadderConstant]
    positivity

/-- Higher even moments can be controlled using the preceding moment on
a short interval ending at t. This avoids an assumption on initial scores
and proves the correct t^(-n) rate with constants independent of the horizon. -/
theorem score_ladder_uniform_entry (I : ℕ → ℝ → ℝ) (T : ℝ) (c C : ℕ → ℝ)
    (hc : ∀ n, 0<c n) (hC : ∀ n, 0≤C n)
    (hzero : ∀ t∈Ioo 0 T, I 0 t=1)
    (hpos : ∀ n t, t∈Ioo 0 T → 0≤I n t)
    (hd : ∀ n t, t∈Ioo 0 T → DifferentiableAt ℝ (I (n+1)) t)
    (he : ∀ n B, 0<B → ∀ t∈Ioo 0 T, I n t≤B →
      deriv (I (n+1)) t≤-(c n/B)*(I (n+1) t)^2+C n*(1+I (n+1) t)) :
    ∀ n t, t∈Ioo 0 T → I n t≤scoreLadderConstant c C n*(1+1/t)^n := by
  intro n
  induction n with
  | zero => intro t ht; simp [hzero t ht,scoreLadderConstant]
  | succ n ih =>
    intro t ht
    let u := 1+1/t
    let d := min (t/2) 1
    let B := 1+scoreLadderConstant c C n*2^n*u^n
    have hu : 1≤u := by dsimp [u]; linarith [one_div_pos.mpr ht.1]
    have hu0 : 0≤u := le_trans zero_le_one hu
    have hA := scoreLadderConstant_positive c C hc n
    have hcn := hc n
    have hCn := hC n
    have hB : 1≤B := by
      dsimp [B]
      have hp : 0≤scoreLadderConstant c C n*2^n*u^n := by positivity
      linarith
    have hB0 : 0<B := lt_of_lt_of_le zero_lt_one hB
    have hdn : 0<d := lt_min (by linarith [ht.1]) zero_lt_one
    have hdt : d≤t/2 := min_le_left _ _
    have hd1 : d≤1 := min_le_right _ _
    have ha : 0<t-d := by linarith [ht.1]
    have hab : t-d<t := by linarith
    have hsub (s : ℝ) (hs : s∈Icc (t-d) t) : s∈Ioo 0 T :=
      ⟨ha.trans_le hs.1,hs.2.trans_lt ht.2⟩
    have hlow (s : ℝ) (hs : s∈Icc (t-d) t) : I n s≤B := by
      have hs0 := (hsub s hs).1
      have hsHalf : t/2≤s := by linarith [hs.1]
      have hinv : 1/s≤2/t := (div_le_div_iff₀ hs0 ht.1).mpr (by linarith)
      have huS : 1+1/s≤2*u := by
        dsimp [u]
        simp only [div_eq_mul_inv] at hinv ⊢
        linarith
      have hp := pow_le_pow_left₀ (by positivity : 0≤1+1/s) huS n
      have hmul := mul_le_mul_of_nonneg_left hp hA.le
      rw [mul_pow] at hmul
      have hb := ih s (hsub s hs)
      dsimp [B]
      nlinarith
    have hi := riccati_interval_entry (I (n+1)) (t-d) t (c n/B) (C n)
      hab (div_pos (hc n) hB0) (hC n)
      (fun s hs => hd n s (hsub s hs)) (fun s hs => hpos (n+1) s (hsub s hs))
      (fun s hs => he n B hB0 s (hsub s ⟨hs.1.le,hs.2.le⟩) (hlow s ⟨hs.1.le,hs.2.le⟩))
    rw [show t-(t-d)=d by ring] at hi
    have hcB : 0<c n/B := div_pos (hc n) hB0
    have hK : 2*(c n/B)*(1+C n/(c n/B))+C n=2*(c n/B)+3*C n := by
      field_simp [hcn.ne',hB0.ne']
      <;> ring
    rw [hK] at hi
    have hcLe : c n/B≤c n := (div_le_iff₀ hB0).mpr (by nlinarith [hc n])
    have hk0 : 0≤2*(c n/B)+3*C n := by positivity
    have hExp : Real.exp ((2*(c n/B)+3*C n)*d)≤Real.exp (2*c n+3*C n) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hi2 : I (n+1) t≤Real.exp (2*c n+3*C n)*B/c n*(1/d) := by
      have hh := hi.trans (div_le_div_of_nonneg_right hExp (mul_pos hcB hdn).le)
      convert hh using 1 <;> field_simp <;> ring
    have hdInv : 1/d≤2*u := by
      apply (div_le_iff₀ hdn).mpr
      dsimp [d,u]
      by_cases hsmall : t/2≤1
      · rw [min_eq_left hsmall]
        field_simp [ht.1.ne']
        nlinarith [ht.1]
      · rw [min_eq_right (le_of_not_ge hsmall)]
        linarith [one_div_pos.mpr ht.1]
    have hBbound : B≤(1+scoreLadderConstant c C n*2^n)*u^n := by
      have hp := one_le_pow₀ hu (n := n)
      dsimp [B]
      nlinarith
    have hbmul := mul_le_mul_of_nonneg_left hBbound
      (div_nonneg (Real.exp_pos (2*c n+3*C n)).le (hc n).le)
    have hfirst := mul_le_mul_of_nonneg_right hbmul (one_div_pos.mpr hdn).le
    have hsecond := mul_le_mul_of_nonneg_left hdInv
      (show 0≤(Real.exp (2*c n+3*C n)/c n)*((1+scoreLadderConstant c C n*2^n)*u^n) by positivity)
    dsimp [scoreLadderConstant]
    change I (n+1) t≤(2*Real.exp (2*c n+3*C n)*(1+scoreLadderConstant c C n*2^n)/c n)*u^(n+1)
    rw [pow_succ]
    calc
      I (n+1) t≤Real.exp (2*c n+3*C n)*B/c n*(1/d) := hi2
      _=(Real.exp (2*c n+3*C n)/c n)*B*(1/d) := by ring
      _≤(Real.exp (2*c n+3*C n)/c n)*
          ((1+scoreLadderConstant c C n*2^n)*u^n)*(2*u) := hfirst.trans hsecond
      _=_ := by ring

end
end LSV
