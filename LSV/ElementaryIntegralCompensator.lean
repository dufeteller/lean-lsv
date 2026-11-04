import LSV.ElementaryIntegralRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The square compensator of a single stopped martingale increment.
The unbounded multiplier M_s is justified by L2 products. -/
theorem martingale_segment_square_compensated {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (s u : ι) (hsu : s ≤ u) :
    Martingale (fun t ω => (M (min t u) ω-M (min t s) ω)^2-
      (A (min t u) ω-A (min t s) ω)) ℱ μ := by
  let X := fun t ω => M (min t u) ω-M (min t s) ω
  have hX : Martingale X ℱ μ := (martingale_deterministic_stop μ ℱ M hM u).sub
    (martingale_deterministic_stop μ ℱ M hM s)
  have hz (t : ι) (ht : t ≤ s) (ω : Ω) : X t ω=0 := by
    dsimp [X]
    rw [min_eq_left ht,min_eq_left (ht.trans hsu),sub_self]
  have hcross := martingale_mul_after_zero μ ℱ X hX s hz (M s) (hM.stronglyMeasurable s)
    (fun t => (hM2 s).integrable_mul ((hM2 _).sub (hM2 _)))
  have h := ((martingale_deterministic_stop μ ℱ _ hQ u).sub
    (martingale_deterministic_stop μ ℱ _ hQ s)).sub (hcross.smul 2)
  have he : ((fun t => (fun r ω => (M r ω)^2-A r ω) (min t u))-
      (fun t => (fun r ω => (M r ω)^2-A r ω) (min t s)))-
      (2:ℝ) • (fun t ω => M s ω*X t ω) =
      (fun t ω => (M (min t u) ω-M (min t s) ω)^2-(A (min t u) ω-A (min t s) ω)) := by
    funext t ω
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    by_cases ht : t ≤ s
    · simp [min_eq_left ht,min_eq_left (ht.trans hsu),hz t ht ω]
    · simp only [min_eq_right (le_of_not_ge ht)]
      dsimp [X]
      rw [min_eq_right (le_of_not_ge ht)]
      ring
  rw [← he]
  exact h

theorem elementaryMartingaleSegment_square_compensated {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (s u : ι) (hsu : s ≤ u)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ ω, |H ω| ≤ C) :
    Martingale (fun t ω => (elementaryMartingaleSegment M s u H t ω)^2-
      (H ω)^2*(A (min t u) ω-A (min t s) ω)) ℱ μ := by
  let Q := fun t ω => (M (min t u) ω-M (min t s) ω)^2-(A (min t u) ω-A (min t s) ω)
  have hQX : Martingale Q ℱ μ := martingale_segment_square_compensated μ ℱ M A hM hQ hM2 s u hsu
  have hz (t : ι) (ht : t ≤ s) (ω : Ω) : Q t ω=0 := by
    simp [Q,min_eq_left ht,min_eq_left (ht.trans hsu)]
  have hHb (ω : Ω) : |(H ω)^2| ≤ C^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hb ω)
  have h := martingale_mul_after_zero μ ℱ Q hQX s hz (fun ω => (H ω)^2) (hH.pow 2) (fun t =>
    (hQX.integrable t).bdd_mul ((hH.mono (ℱ.le s)).aestronglyMeasurable.pow 2)
      (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hHb ω)))
  have he : (fun t ω => (H ω)^2*Q t ω)=(fun t ω => (elementaryMartingaleSegment M s u H t ω)^2-
      (H ω)^2*(A (min t u) ω-A (min t s) ω)) := by
    funext t ω
    dsimp [Q,elementaryMartingaleSegment]
    ring
  rw [← he]
  exact h

theorem elementaryMartingaleProcess_memLp_two {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) (M : ι → Ω → ℝ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ)
    (hH : ∀ k<N, AEStronglyMeasurable (H k) μ) (C : ℝ) (hb : ∀ k<N, ∀ ω, |H k ω| ≤ C)
    (t : ι) : MemLp (elementaryMartingaleProcess M τ H N t) 2 μ := by
  apply memLp_finsetSum
  intro k hk
  exact memLp_two_bounded_mul μ _ _ ((hM2 _).sub (hM2 _))
    (hH k (Finset.mem_range.mp hk)) C (hb k (Finset.mem_range.mp hk))

theorem elementaryMartingaleProcess_after_terminal {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N : ℕ) (t : ι) (ht : τ N ≤ t) (ω : Ω) :
    elementaryMartingaleProcess M τ H N t ω=elementaryMartingaleProcess M τ H N (τ N) ω := by
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k+1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
  simp only [elementaryMartingaleSegment,min_eq_right (hτ hkN),
    min_eq_right (hτ (Nat.le_of_succ_le hkN)),min_eq_right ((hτ hkN).trans ht),
    min_eq_right ((hτ (Nat.le_of_succ_le hkN)).trans ht)]

/-- Candidate bracket of the elementary integral, defined from A. -/
def elementaryIntegralCompensator {Ω ι : Type*} [LinearOrder ι]
    (A : ι → Ω → ℝ) (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ) (t : ι) (ω : Ω) : ℝ :=
  ∑ k∈Finset.range N, (H k ω)^2*(A (min t (τ (k+1))) ω-A (min t (τ k)) ω)

/-- Full quadratic compensator, at all times, for an elementary stochastic
integral. The cross-terms are martingales with justified L2 products. -/
theorem elementaryMartingaleProcess_square_compensated {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (hH : ∀ k, StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ k ω, |H k ω| ≤ C) (N : ℕ) :
    Martingale (fun t ω => (elementaryMartingaleProcess M τ H N t ω)^2-
      elementaryIntegralCompensator A τ H N t ω) ℱ μ := by
  induction N with
  | zero =>
    have he : (fun t ω => (elementaryMartingaleProcess M τ H 0 t ω)^2-
        elementaryIntegralCompensator A τ H 0 t ω)=(fun _ _ => (0:ℝ)) := by
      funext t ω
      simp [elementaryMartingaleProcess,elementaryIntegralCompensator]
    rw [he]
    exact martingale_const ℱ μ 0
  | succ N ih =>
    let I := elementaryMartingaleProcess M τ H N
    let X := elementaryMartingaleSegment M (τ N) (τ (N+1)) (H N)
    have hI := elementaryMartingaleProcess_martingale μ ℱ M hM hM2 τ hτ H hH C hb N
    have hI2 := elementaryMartingaleProcess_memLp_two μ M hM2 τ H N
      (fun k _ => ((hH k).mono (ℱ.le _)).aestronglyMeasurable) C (fun k _ => hb k)
    have hX := elementaryMartingaleSegment_martingale μ ℱ M hM hM2 _ _ (hτ (Nat.le_succ N))
      (H N) (hH N) C (hb N)
    have hz (t : ι) (ht : t ≤ τ N) (ω : Ω) : X t ω=0 := by
      simp [X,elementaryMartingaleSegment,min_eq_left ht,min_eq_left (ht.trans (hτ (Nat.le_succ N)))]
    have hX2 (t : ι) : MemLp (X t) 2 μ := memLp_two_bounded_mul μ _ _ ((hM2 _).sub (hM2 _))
      ((hH N).mono (ℱ.le _)).aestronglyMeasurable C (hb N)
    have hcross := martingale_mul_after_zero μ ℱ X hX (τ N) hz (I (τ N))
      (hI.stronglyMeasurable _) (fun t => (hI2 _).integrable_mul (hX2 t))
    have hlocal := elementaryMartingaleSegment_square_compensated μ ℱ M A hM hQ hM2 _ _
      (hτ (Nat.le_succ N)) (H N) (hH N) C hC (hb N)
    have h := (ih.add hlocal).add (hcross.smul 2)
    have he : (fun t ω => (elementaryMartingaleProcess M τ H (N+1) t ω)^2-
        elementaryIntegralCompensator A τ H (N+1) t ω)=
      ((fun t ω => (elementaryMartingaleProcess M τ H N t ω)^2-
        elementaryIntegralCompensator A τ H N t ω)+
       (fun t ω => (elementaryMartingaleSegment M (τ N) (τ (N+1)) (H N) t ω)^2-
         (H N ω)^2*(A (min t (τ (N+1))) ω-A (min t (τ N)) ω)))+
       (2:ℝ) • (fun t ω => I (τ N) ω*X t ω) := by
      funext t ω
      have hprod : I t ω*X t ω=I (τ N) ω*X t ω := by
        by_cases ht : t ≤ τ N
        · rw [hz t ht ω,mul_zero,mul_zero]
        · rw [show I t ω=I (τ N) ω from
            elementaryMartingaleProcess_after_terminal M τ hτ H N t (le_of_not_ge ht) ω]
      simp only [elementaryMartingaleProcess,elementaryIntegralCompensator,Finset.sum_range_succ,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      dsimp [I,X] at hprod ⊢
      simp only [elementaryMartingaleProcess] at hprod ⊢
      nlinarith [hprod]
    rw [he]
    exact h

end
end LSV
