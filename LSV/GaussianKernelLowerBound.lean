import LSV.QuantitativeKernelChaining

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A concrete finite number of steps: n is the ceiling of the maximum
budget, and N=n+1. The upper bound is needed for a Gaussian, rather than
merely positive, final lower bound. -/
theorem quantitative_chain_step_selection (τ δ r D : ℝ)
    (hτ : 0<τ) (hδ : 0<δ) (hr : 0<r) (hD : 0≤D) :
    ∃ n : ℕ,
      τ/((n+1:ℕ):ℝ)≤δ ∧
      D≤((n+1:ℕ):ℝ)*r*Real.sqrt (τ/((n+1:ℕ):ℝ))/2 ∧
      (n:ℝ)≤1+τ/δ+4*D^2/(r^2*τ) := by
  let A := τ/δ
  let B := 4*D^2/(r^2*τ)
  let n := Nat.ceil (max A B)
  let N : ℝ := ((n+1:ℕ):ℝ)
  have hA : 0<A := div_pos hτ hδ
  have hB : 0≤B := by dsimp [B]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have hn : max A B≤(n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ)<max A B+1 := Nat.ceil_lt_add_one (hA.le.trans (le_max_left _ _))
  have hNn : (n:ℝ)<N := by dsimp [N]; push_cast; linarith
  have hAN : A<N := (le_max_left _ _).trans_lt (hn.trans_lt hNn)
  have hBN : B<N := (le_max_right _ _).trans_lt (hn.trans_lt hNn)
  have hh : 0<τ/N := div_pos hτ hN
  have hrad : 0≤N*r*Real.sqrt (τ/N)/2 := by positivity
  have hsq : (N*r*Real.sqrt (τ/N)/2)^2=N*r^2*τ/4 := by
    rw [div_pow,mul_pow,mul_pow,Real.sq_sqrt hh.le]
    field_simp
    norm_num
  refine ⟨n,?_,?_,?_⟩
  · change τ/N≤δ
    have hh := (div_lt_iff₀ hδ).mp hAN
    apply (div_le_iff₀ hN).mpr
    nlinarith
  · change D≤N*r*Real.sqrt (τ/N)/2
    apply (sq_le_sq₀ hD hrad).mp
    rw [hsq]
    have hh := (div_lt_iff₀ (by positivity : 0<r^2*τ)).mp hBN
    nlinarith
  · have hm : max A B≤A+B := max_le (by linarith) (by linarith)
    change (n:ℝ)≤1+A+B
    linarith

namespace ScalarKernelQuantitativeHypotheses

/-- Explicit global exponential lower bound obtained from the actual finite
chain. All kernel transition properties remain the stated hypotheses. -/
theorem global_exponential_lower
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r κ : ℝ}
    (d : ScalarKernelQuantitativeHypotheses P T δ r κ)
    (s t x y : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    κ/Real.sqrt (t-s)*Real.exp (Real.log (min 1 (κ*r/2))*
      (1+T/δ+4*|x-y|^2/(r^2*(t-s))))≤P s t x y := by
  let τ := t-s
  have hτ : 0<τ := sub_pos.mpr hst
  have hr := d.radius_pos
  have hk := d.local_constant_pos
  have hδ := d.delta_pos
  let γ := min 1 (κ*r/2)
  have hγ : 0<γ := lt_min (by norm_num) (by positivity)
  have hγ1 : γ≤1 := min_le_left _ _
  have hγb : γ≤κ*r/2 := min_le_right _ _
  have hlog : Real.log γ≤0 := Real.log_nonpos hγ.le hγ1
  obtain ⟨n,hnδ,hnxy,hnB⟩ := quantitative_chain_step_selection τ δ r |x-y| hτ hδ hr (abs_nonneg _)
  let N : ℝ := ((n+1:ℕ):ℝ)
  let h := τ/N
  have hN : 0<N := by dsimp [N]; positivity
  have hN1 : 1≤N := by dsimp [N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hh : 0<h := div_pos hτ hN
  have hhτ : h≤τ := (div_le_iff₀ hN).mpr (by nlinarith)
  have hend : s+N*h=t := by dsimp [h,τ]; rw [mul_div_cancel₀ _ hN.ne']; ring
  have hchain := d.equal_steps h hh hnδ n s x y hs (by change s+N*h≤T; rwa [hend]) hnxy
  change κ/Real.sqrt h*(κ*r/2)^n≤P s (s+N*h) x y at hchain
  rw [hend] at hchain
  have hbudget : (n:ℝ)≤1+T/δ+4*|x-y|^2/(r^2*τ) := by
    have htime : τ≤T := by dsimp [τ]; linarith
    exact hnB.trans (by gcongr)
  have hexp : Real.exp (Real.log γ*(1+T/δ+4*|x-y|^2/(r^2*τ)))≤γ^n := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hbudget hlog)
    rw [mul_comm (Real.log γ) (n:ℝ),Real.exp_nat_mul,Real.exp_log hγ] at hh
    exact hh
  have hκ : κ/Real.sqrt τ≤κ/Real.sqrt h :=
    div_le_div_of_nonneg_left hk.le (Real.sqrt_pos.mpr hh) (Real.sqrt_le_sqrt hhτ)
  have hpow : γ^n≤(κ*r/2)^n := pow_le_pow_left₀ hγ.le hγb n
  calc
    _ ≤ κ/Real.sqrt τ*γ^n := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ κ/Real.sqrt h*(κ*r/2)^n := mul_le_mul hκ hpow (by positivity) (by positivity)
    _ ≤ _ := hchain

/-- Gaussian form of the quantitative lower bound. The constants depend
only on the time horizon and the local transition budgets. -/
theorem global_gaussian_lower
    {P : ℝ → ℝ → ℝ → ℝ → ℝ} {T δ r κ : ℝ}
    (d : ScalarKernelQuantitativeHypotheses P T δ r κ) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ s t x y,0≤s → s<t → t≤T →
      c/Real.sqrt (t-s)*Real.exp (-C*|x-y|^2/(t-s))≤P s t x y := by
  let γ := min 1 (κ*r/2)
  let c := κ*Real.exp (Real.log γ*(1+T/δ))
  let C := -4*Real.log γ/r^2+1
  have hr := d.radius_pos
  have hk := d.local_constant_pos
  have hγ : 0<γ := lt_min (by norm_num) (by positivity)
  have hlog : Real.log γ≤0 := Real.log_nonpos hγ.le (min_le_left _ _)
  have hC0 : 0≤-4*Real.log γ/r^2 := div_nonneg (by linarith) (sq_nonneg _)
  refine ⟨c,C,by dsimp [c]; positivity,by dsimp [C]; linarith,?_⟩
  intro s t x y hs hst ht
  have hτ : 0<t-s := sub_pos.mpr hst
  have hsq : 0≤|x-y|^2 := sq_nonneg _
  have he : c/Real.sqrt (t-s)*Real.exp (-(-4*Real.log γ/r^2)*|x-y|^2/(t-s))=
      κ/Real.sqrt (t-s)*Real.exp (Real.log γ*(1+T/δ+4*|x-y|^2/(r^2*(t-s)))) := by
    dsimp [c]
    rw [show Real.log γ*(1+T/δ+4*|x-y|^2/(r^2*(t-s)))=
      Real.log γ*(1+T/δ)+ -(-4*Real.log γ/r^2)*|x-y|^2/(t-s) by
        simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
        ring,
      Real.exp_add]
    ring
  apply le_trans ?_ (d.global_exponential_lower s t x y hs hst ht)
  rw [← he]
  apply mul_le_mul_of_nonneg_left ?_ (by dsimp [c]; positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right ?_ hτ.le
  dsimp [C]
  nlinarith

end ScalarKernelQuantitativeHypotheses
end
end LSV
