import LSV.ScalarSmoothedPointBounds
import LSV.ScalarQuadraticTrace

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

def timeJetSliceBudget (d : SmoothPeriodicScalarInput) (n : ℕ) : ℝ :=
  (d.fluxJetBudget (n+2)+d.fluxJetBudget (n+1))/d.L+
    (d.fluxJetBudget (n+2)+d.fluxJetBudget (n+1))+
    (d.fluxJetBudget (n+3)+d.fluxJetBudget (n+2))

theorem timeJetSliceBudget_nonnegative (d : SmoothPeriodicScalarInput) (n : ℕ) :
    0≤d.timeJetSliceBudget n := by
  have := d.hL.le
  have h₁ := d.fluxJetBudget_nonnegative (n+1)
  have h₂ := d.fluxJetBudget_nonnegative (n+2)
  have h₃ := d.fluxJetBudget_nonnegative (n+3)
  unfold timeJetSliceBudget
  positivity

theorem smoothedTimeJet_slice_square_budget (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ)
    (x : ℝ) (hx : x∈Icc 0 d.L) :
    (∫ t in Icc 0 d.T, (d.smoothedTimeJet K n (t,x))^2)≤d.timeJetSliceBudget n := by
  have h := scalar_rectangle_slice_square_bound d.T d.L d.hL
    (d.smoothedTimeJet K n) (d.smoothedTimeJet K (n+1))
    (d.smoothedTimeJet_continuous K n) (d.smoothedTimeJet_continuous K (n+1))
    (fun t y _ => d.smoothedTimeJet_hasDerivAt_space K n t y) x hx
  have he (k : ℕ) :
      (∫ t in Icc 0 d.T, ∫ y in Icc 0 d.L, (d.smoothedTimeJet K k (t,y))^2)=
      ∫ tx, (d.smoothedTimeJet K k tx)^2 ∂d.scalarOccupationBase :=
    rectIntegral_eq_product_integral d.T d.L _ ((d.smoothedTimeJet_continuous K k).pow 2)
  rw [he n,he (n+1)] at h
  have h₀ := d.smoothedTimeJet_square_budget K hn hm n
  have h₁ := d.smoothedTimeJet_square_budget K hn hm (n+1)
  have h₂ := add_le_add (add_le_add (div_le_div_of_nonneg_right h₀ d.hL.le) h₀) h₁
  exact h.trans (by simpa only [timeJetSliceBudget,Nat.add_assoc,Nat.reduceAdd] using h₂)

/-- Uniform half-Hölder control in time, stated in squared form to avoid
choosing square roots of constants. Both endpoints are included. -/
theorem smoothedDensity_jet_time_modulus (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ)
    (s t x : ℝ) (hs : s∈Icc 0 d.T) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) :
    (d.smoothedDensity (K.iterDerivative n) t x-d.smoothedDensity (K.iterDerivative n) s x)^2≤
      |t-s| *d.timeJetSliceBudget n := by
  have hmap : Continuous (fun r : ℝ => (r,x)) := continuous_id.prodMk continuous_const
  have hf : Continuous (fun r => d.smoothedDensity (K.iterDerivative n) r x) := by
    simpa only [Function.comp_def] using
      (d.smoothedDensity_joint_continuous (K.iterDerivative n)).comp hmap
  have hg : Continuous (fun r => d.smoothedTimeJet K n (r,x)) := by
    simpa only [Function.comp_def] using (d.smoothedTimeJet_continuous K n).comp hmap
  have h := scalar_interval_square_oscillation d.T
    (fun r => d.smoothedDensity (K.iterDerivative n) r x) (fun r => d.smoothedTimeJet K n (r,x))
    hf hg
    (fun r hr => d.smoothedDensity_jet_hasDerivAt_time K n r hr x) t s ht hs
  exact h.trans (mul_le_mul_of_nonneg_left
    (d.smoothedTimeJet_slice_square_budget K hn hm n x hx) (abs_nonneg _))

/-- Uniform spatial Lipschitz control follows from the next jet bound. -/
theorem smoothedDensity_jet_space_modulus (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ)
    (t x y : ℝ) (ht : t∈Icc 0 d.T) (hx : x∈Icc 0 d.L) (hy : y∈Icc 0 d.L) :
    |d.smoothedDensity (K.iterDerivative n) t x-d.smoothedDensity (K.iterDerivative n) t y|≤
      d.densityJetPointBudget (n+1)*|x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := d.smoothedDensity (K.iterDerivative n) t)
    (f' := d.smoothedDensity (K.iterDerivative (n+1)) t)
    (fun z _ => ((K.iterDerivative n).average_hasDerivAt d.hL (d.weakLaw t) z).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using d.smoothedDensity_jet_point_bound K hn hm (n+1) t z ht hz)
    (convex_Icc 0 d.L) hy hx
  simpa only [Real.norm_eq_abs] using h

/-- One common modulus on the closed space-time cylinder for the actual
regularized derivatives. It is independent of the positive unit-mass kernel. -/
theorem smoothedDensity_jet_joint_modulus (d : SmoothPeriodicScalarInput)
    (K : ScalarPeriodicKernel d.L) (hn : ∀ x, 0≤K.value x)
    (hm : (∫ x in Icc 0 d.L, K.value x)=1) (n : ℕ)
    (s t x y : ℝ) (hs : s∈Icc 0 d.T) (ht : t∈Icc 0 d.T)
    (hx : x∈Icc 0 d.L) (hy : y∈Icc 0 d.L) :
    (d.smoothedDensity (K.iterDerivative n) t x-d.smoothedDensity (K.iterDerivative n) s y)^2≤
      2*|t-s| *d.timeJetSliceBudget n+2*(d.densityJetPointBudget (n+1))^2*|x-y|^2 := by
  have h₁ := d.smoothedDensity_jet_time_modulus K hn hm n s t x hs ht hx
  have h₂ := d.smoothedDensity_jet_space_modulus K hn hm n s x y hs hx hy
  have h₃ := mul_self_le_mul_self (abs_nonneg _) h₂
  have h₄ := sq_nonneg ((d.smoothedDensity (K.iterDerivative n) t x-
    d.smoothedDensity (K.iterDerivative n) s x)-
    (d.smoothedDensity (K.iterDerivative n) s x-d.smoothedDensity (K.iterDerivative n) s y))
  simp only [← sq,sq_abs,mul_pow] at h₃
  rw [sq_abs]
  nlinarith

end SmoothPeriodicScalarInput
end
end LSV
