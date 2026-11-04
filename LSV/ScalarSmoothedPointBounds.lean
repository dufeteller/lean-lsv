import LSV.ScalarSmoothedJetBudgets

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem rectangle_abs_of_square_budget (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F) (C : ℝ)
    (hb : (∫ tx, (F tx)^2 ∂d.scalarOccupationBase)≤C) :
    (∫ t in Icc 0 d.T, ∫ x in Icc 0 d.L, |F (t,x)|)≤d.T*d.L+C := by
  have h := scalar_rectangle_abs_le_square d.T d.L d.hT.le d.hL.le F hF
  have he := rectIntegral_eq_product_integral d.T d.L (fun tx => (F tx)^2) (hF.pow 2)
  change (∫ t in Icc 0 d.T, ∫ x in Icc 0 d.L, (F (t,x))^2)=
    ∫ tx, (F tx)^2 ∂d.scalarOccupationBase at he
  rw [he] at h
  exact h.trans (add_le_add le_rfl hb)

/-- An explicit finite constant independent of the smoothing kernel.
It is a fixed-torus constant, not a uniform constant over expanding tori. -/
def densityJetPointBudget (d : SmoothPeriodicScalarInput) (n : ℕ) : ℝ :=
  ((d.T*d.L+d.densityJetBudget n)/d.L+(d.T*d.L+d.densityJetBudget (n+1)))/d.T+
    (d.T*d.L+d.fluxJetBudget (n+2)+d.fluxJetBudget (n+1))/d.L+
    (d.T*d.L+d.fluxJetBudget (n+3)+d.fluxJetBudget (n+2))

theorem densityJetPointBudget_nonnegative (d : SmoothPeriodicScalarInput) (n : ℕ) :
    0≤d.densityJetPointBudget n := by
  have := d.hT.le
  have := d.hL.le
  have hq₀ := d.densityJetBudget_nonnegative n
  have hq₁ := d.densityJetBudget_nonnegative (n+1)
  have hA₁ := d.fluxJetBudget_nonnegative (n+1)
  have hA₂ := d.fluxJetBudget_nonnegative (n+2)
  have hA₃ := d.fluxJetBudget_nonnegative (n+3)
  unfold densityJetPointBudget
  positivity

/-- Uniform pointwise control of every spatial derivative of the actual
regularized marginal, including both time endpoints. The only input is the
original smooth periodic coefficient and initial density; no classical q is
assumed and no derivative norm of K enters the right hand side. -/
theorem smoothedDensity_jet_point_bound (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ)
    (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    |d.smoothedDensity (K.iterDerivative n) t x|≤d.densityJetPointBudget n := by
  have h := scalar_rectangle_value_bound d.T d.L d.hT d.hL
    (fun tx => d.smoothedDensity (K.iterDerivative n) tx.1 tx.2)
    (fun tx => d.smoothedDensity (K.iterDerivative (n+1)) tx.1 tx.2)
    (d.smoothedTimeJet K n) (d.smoothedTimeJet K (n+1))
    (d.smoothedDensity_joint_continuous _) (d.smoothedDensity_joint_continuous _)
    (d.smoothedTimeJet_continuous _ _) (d.smoothedTimeJet_continuous _ _)
    (fun s y _ => (K.iterDerivative n).average_hasDerivAt d.hL (d.weakLaw s) y)
    (fun y s hs => d.smoothedDensity_jet_hasDerivAt_time K n s hs y)
    (fun s y _ => d.smoothedTimeJet_hasDerivAt_space K n s y) t x ht hx
  have h₀ := d.rectangle_abs_of_square_budget _ (d.smoothedDensity_joint_continuous _)
    _ (d.smoothedDensity_jet_square_budget K hn hm n)
  have h₁ := d.rectangle_abs_of_square_budget _ (d.smoothedDensity_joint_continuous _)
    _ (d.smoothedDensity_jet_square_budget K hn hm (n+1))
  have h₂ := d.rectangle_abs_of_square_budget _ (d.smoothedTimeJet_continuous K n)
    _ (d.smoothedTimeJet_square_budget K hn hm n)
  have h₃ := d.rectangle_abs_of_square_budget _ (d.smoothedTimeJet_continuous K (n+1))
    _ (d.smoothedTimeJet_square_budget K hn hm (n+1))
  have h₄ := div_le_div_of_nonneg_right
    (add_le_add (div_le_div_of_nonneg_right h₀ d.hL.le) h₁) d.hT.le
  have h₅ := add_le_add (add_le_add h₄ (div_le_div_of_nonneg_right h₂ d.hL.le)) h₃
  exact h.trans (by simpa only [densityJetPointBudget,Nat.add_assoc,Nat.reduceAdd,add_assoc] using h₅)

/-- Concrete compact regularizations satisfy the bound uniformly in their
radius, with the same constructed weak law and the same time traces. -/
theorem compact_smoothed_jet_point_bound (d : SmoothPeriodicScalarInput) (n : ℕ)
    (δ : ℝ) (hδ : 0<δ) (hsmall : δ<d.L/2)
    (t x : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    let K := scalarCompactKernel d.L δ d.hL hδ
    |d.smoothedDensity (K.iterDerivative n) t x|≤d.densityJetPointBudget n :=
  d.smoothedDensity_jet_point_bound _ (scalarCompactKernel_nonnegative _ _ _ _)
    (scalarCompactKernel_mass _ _ _ _ hsmall) n t x ht hx

end SmoothPeriodicScalarInput
end
end LSV
