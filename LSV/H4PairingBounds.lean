import LSV.FiniteGridSpatialControl

open MeasureTheory Set Filter
open scoped ContDiff BigOperators Topology
namespace LSV
noncomputable section

/-- Cauchy--Schwarz for the ACTUAL integrated H4 derivative pairing. It
is derived componentwise and then summed over the genuine multiindices. -/
theorem h4Pairing_cauchy_schwarz (Lx Ly : ℝ) (f g : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    (h4Pairing Lx Ly f g)^2 ≤ h4Energy Lx Ly f*h4Energy Lx Ly g := by
  have h1 (γ : ℕ × ℕ) (_hγ : γ ∈ h4Indices) :
      0 ≤ rectIntegral Lx Ly (fun x y => (mixedPartial γ f (x,y))^2) :=
    integral_nonneg (fun x => integral_nonneg (fun y => sq_nonneg _))
  have h2 (γ : ℕ × ℕ) (_hγ : γ ∈ h4Indices) :
      0 ≤ rectIntegral Lx Ly (fun x y => (mixedPartial γ g (x,y))^2) :=
    integral_nonneg (fun x => integral_nonneg (fun y => sq_nonneg _))
  have h3 (γ : ℕ × ℕ) (_hγ : γ ∈ h4Indices) :
      (rectIntegral Lx Ly (fun x y => mixedPartial γ f (x,y)*mixedPartial γ g (x,y)))^2 ≤
      (rectIntegral Lx Ly (fun x y => (mixedPartial γ f (x,y))^2))*
      (rectIntegral Lx Ly (fun x y => (mixedPartial γ g (x,y))^2)) := by
    have hh := rectangle_weighted_cauchy_schwarz Lx Ly (fun _ => 1)
      (mixedPartial γ f) (mixedPartial γ g) continuous_const
      (mixedPartial_smooth γ f hf).continuous (mixedPartial_smooth γ g hg).continuous (fun _ => zero_le_one)
    simpa only [one_mul] using hh
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul h4Indices h1 h2 h3

/-- The cumulative H4 penalty against a fixed smooth test is controlled by
the actual penalty energy. The bound is squared, so no choice of square
root representative is hidden in the statement. -/
theorem h4_penalty_sum_bound {N : ℕ} (Lx Ly τ κ T R : ℝ)
    (hτ : 0 ≤ τ) (hκ : 0 ≤ κ) (hTime : (N:ℝ)*τ=T)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : Fin N → ℝ × ℝ → ℝ) (hz : ∀ i, ContDiff ℝ ∞ (z i))
    (henergy : (∑ i, τ*κ*h4Energy Lx Ly (z i)) ≤ R) :
    (∑ i, τ*κ*|h4Pairing Lx Ly φ (z i)|)^2 ≤ κ*T*h4Energy Lx Ly φ*R := by
  have hc := h4Energy_nonnegative Lx Ly φ
  have he (i : Fin N) := h4Energy_nonnegative Lx Ly (z i)
  have hcs (i : Fin N) := h4Pairing_cauchy_schwarz Lx Ly φ (z i) hφ (hz i)
  have hpoint (i : Fin N) (_hi : i ∈ (Finset.univ : Finset (Fin N))) :
      (τ*κ*|h4Pairing Lx Ly φ (z i)|)^2 ≤
        (τ*κ*h4Energy Lx Ly (z i))*(τ*κ*h4Energy Lx Ly φ) := by
    have hh := mul_le_mul_of_nonneg_left (hcs i) (sq_nonneg (τ*κ))
    simpa only [mul_pow,sq_abs] using (by convert hh using 1 <;> ring)
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => mul_nonneg (mul_nonneg hτ hκ) (he i))
    (fun _ _ => mul_nonneg (mul_nonneg hτ hκ) hc) hpoint
  have hconst : (∑ _i : Fin N, τ*κ*h4Energy Lx Ly φ)=κ*T*h4Energy Lx Ly φ := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    calc
      _ = κ*((N:ℝ)*τ)*h4Energy Lx Ly φ := by ring
      _ = _ := by rw [hTime]
  rw [hconst] at hh
  have hT : 0 ≤ T := by rw [← hTime]; positivity
  have hm := mul_le_mul_of_nonneg_right henergy (mul_nonneg (mul_nonneg hκ hT) hc)
  exact hh.trans (by nlinarith)

/-- Penalty vanishing for varying time grids and varying Fourier spaces,
from the same uniform actual H4-energy bound. No separate assumption of
vanishing weak residual is introduced. -/
theorem h4_penalty_tendsto_zero (Lx Ly T R : ℝ) (N : ℕ → ℕ) (τ κ : ℕ → ℝ)
    (hτ : ∀ n, 0 ≤ τ n) (hκ : ∀ n, 0 ≤ κ n) (hκ0 : Tendsto κ atTop (𝓝 0))
    (hTime : ∀ n, (N n:ℝ)*τ n=T)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : (n : ℕ) → Fin (N n) → ℝ × ℝ → ℝ) (hz : ∀ n i, ContDiff ℝ ∞ (z n i))
    (henergy : ∀ n, (∑ i : Fin (N n), τ n*κ n*h4Energy Lx Ly (z n i)) ≤ R) :
    Tendsto (fun n => ∑ i : Fin (N n), τ n*κ n*|h4Pairing Lx Ly φ (z n i)|) atTop (𝓝 0) := by
  have hT : 0 ≤ T := by rw [← hTime 0]; exact mul_nonneg (Nat.cast_nonneg _) (hτ 0)
  have hE := h4Energy_nonnegative Lx Ly φ
  have hc (n : ℕ) : 0 ≤ κ n*T*h4Energy Lx Ly φ*|R| :=
    mul_nonneg (mul_nonneg (mul_nonneg (hκ n) hT) hE) (abs_nonneg R)
  have hp (n : ℕ) : 0 ≤ ∑ i : Fin (N n), τ n*κ n*|h4Pairing Lx Ly φ (z n i)| :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (hτ n) (hκ n)) (abs_nonneg _))
  have hb (n : ℕ) : (∑ i : Fin (N n), τ n*κ n*|h4Pairing Lx Ly φ (z n i)|) ≤
      Real.sqrt (κ n*T*h4Energy Lx Ly φ*|R|) := by
    have hh := h4_penalty_sum_bound Lx Ly (τ n) (κ n) T |R| (hτ n) (hκ n) (hTime n)
      φ hφ (z n) (hz n) ((henergy n).trans (le_abs_self R))
    nlinarith [Real.sq_sqrt (hc n),Real.sqrt_nonneg (κ n*T*h4Energy Lx Ly φ*|R|)]
  have ht : Tendsto (fun n => κ n*T*h4Energy Lx Ly φ*|R|) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((hκ0.mul_const T).mul_const (h4Energy Lx Ly φ)).mul_const |R|
  apply squeeze_zero hp hb
  simpa only [Real.sqrt_zero,Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
end
end LSV
