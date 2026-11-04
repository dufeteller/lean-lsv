import LSV.ElementaryMartingaleIsometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Stopping at a deterministic time preserves the original filtration. -/
theorem martingale_deterministic_stop {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (u : ι) :
    Martingale (fun t => M (min t u)) ℱ μ := by
  refine ⟨fun t => (hM.stronglyMeasurable _).mono (ℱ.mono (min_le_left _ _)),?_⟩
  intro s t hst
  by_cases hs : s ≤ u
  · simpa only [min_eq_left hs] using hM.condExp_ae_eq (le_min hst hs)
  · have hus : u ≤ s := le_of_not_ge hs
    have hut : u ≤ t := hus.trans hst
    simp only [min_eq_right hus,min_eq_right hut]
    rw [condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable u).mono (ℱ.mono hus)) (hM.integrable u)]

/-- Multiplying a martingale which vanishes up to s by a F_s-measurable
variable gives a martingale. The case before s uses the tower property. -/
theorem martingale_mul_after_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ)
    (s : ι) (hzero : ∀ t ≤ s, ∀ ω, X t ω=0)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (hi : ∀ t, Integrable (fun ω => H ω*X t ω) μ) :
    Martingale (fun t ω => H ω*X t ω) ℱ μ := by
  have hc (i j : ι) (hij : i ≤ j) (hsi : s ≤ i) :
      condExp (ℱ i) μ (fun ω => H ω*X j ω)=ᵐ[μ] (fun ω => H ω*X i ω) := by
    have hp := condExp_mul_of_stronglyMeasurable_left (hH.mono (ℱ.mono hsi)) (hi j) (hX.integrable j)
    filter_upwards [hp,hX.condExp_ae_eq hij] with ω hp he
    change condExp (ℱ i) μ (fun ω => H ω*X j ω) ω=H ω*condExp (ℱ i) μ (X j) ω at hp
    rw [hp,he]
  refine ⟨?_,?_⟩
  · intro t
    by_cases hst : s ≤ t
    · exact (hH.mono (ℱ.mono hst)).mul (hX.stronglyMeasurable t)
    · have ht : (fun ω => H ω*X t ω)=(fun _ => (0:ℝ)) := by
        funext ω; rw [hzero t (le_of_not_ge hst) ω,mul_zero]
      change StronglyMeasurable[ℱ t] (fun ω => H ω*X t ω)
      rw [ht]; exact stronglyMeasurable_const
  · intro i j hij
    by_cases hsi : s ≤ i
    · exact hc i j hij hsi
    · have his : i ≤ s := le_of_not_ge hsi
      have hiz : (fun ω => H ω*X i ω)=(fun _ => (0:ℝ)) := by
        funext ω; rw [hzero i his ω,mul_zero]
      change condExp (ℱ i) μ (fun ω => H ω*X j ω)=ᵐ[μ] (fun ω => H ω*X i ω)
      rw [hiz]
      by_cases hsj : s ≤ j
      · have hcz := hc s j hsj le_rfl
        have hsz : (fun ω => H ω*X s ω)=(fun _ => (0:ℝ)) := by
          funext ω; rw [hzero s le_rfl ω,mul_zero]
        rw [hsz] at hcz
        have ht := condExp_condExp_of_le (μ:=μ) (f:=fun ω => H ω*X j ω) (ℱ.mono his) (ℱ.le s)
        exact ht.symm.trans ((condExp_congr_ae hcz).trans (by simp))
      · have hjz : (fun ω => H ω*X j ω)=(fun _ => (0:ℝ)) := by
          funext ω; rw [hzero j (le_of_not_ge hsj) ω,mul_zero]
        rw [hjz]; simp

/-- Bounded multiplier version, with integrability supplied by L2. -/
theorem martingale_bounded_after_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) (hX2 : ∀ t, MemLp (X t) 2 μ)
    (s : ι) (hzero : ∀ t ≤ s, ∀ ω, X t ω=0)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hb : ∀ ω, |H ω| ≤ C) :
    Martingale (fun t ω => H ω*X t ω) ℱ μ := by
  apply martingale_mul_after_zero μ ℱ X hX s hzero H hH
  intro t
  exact (memLp_two_bounded_mul μ _ H (hX2 t)
    (hH.mono (ℱ.le s)).aestronglyMeasurable C hb).integrable (by norm_num)

/-- The integral of H 1_(s,u] against M, as a process at every time. -/
def elementaryMartingaleSegment {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (s u : ι) (H : Ω → ℝ) (t : ι) (ω : Ω) : ℝ :=
  H ω*(M (min t u) ω-M (min t s) ω)

theorem elementaryMartingaleSegment_martingale {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (s u : ι) (hsu : s ≤ u) (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hb : ∀ ω, |H ω| ≤ C) :
    Martingale (elementaryMartingaleSegment M s u H) ℱ μ := by
  apply martingale_bounded_after_zero μ ℱ (fun t ω => M (min t u) ω-M (min t s) ω)
    ((martingale_deterministic_stop μ ℱ M hM u).sub (martingale_deterministic_stop μ ℱ M hM s))
    (fun t => (hM2 _).sub (hM2 _)) s _ H hH C hb
  intro t hts ω
  simp only [min_eq_left hts,min_eq_left (hts.trans hsu),sub_self]

theorem elementaryMartingaleSegment_continuous {Ω ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    (M : ι → Ω → ℝ) (hM : ∀ ω, Continuous (fun t => M t ω))
    (s u : ι) (H : Ω → ℝ) (ω : Ω) :
    Continuous (fun t => elementaryMartingaleSegment M s u H t ω) := by
  exact continuous_const.mul (((hM ω).comp (continuous_id.min continuous_const)).sub
    ((hM ω).comp (continuous_id.min continuous_const)))

/-- The full elementary integral is continuous in time, not a step process. -/
def elementaryMartingaleProcess {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ) (t : ι) (ω : Ω) : ℝ :=
  ∑ k∈Finset.range N, elementaryMartingaleSegment M (τ k) (τ (k+1)) (H k) t ω

theorem elementaryMartingaleProcess_martingale {Ω ι : Type*} [MeasurableSpace Ω]
    [LinearOrder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (H : ℕ → Ω → ℝ)
    (hH : ∀ k, StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hb : ∀ k ω, |H k ω| ≤ C) (N : ℕ) :
    Martingale (elementaryMartingaleProcess M τ H N) ℱ μ := by
  induction N with
  | zero =>
    have he : elementaryMartingaleProcess M τ H 0 = (fun _ _ => (0:ℝ)) := by
      funext t ω
      simp only [elementaryMartingaleProcess,Finset.range_zero,Finset.sum_empty]
    rw [he]
    exact martingale_const ℱ μ 0
  | succ N ih =>
    have h := ih.add (elementaryMartingaleSegment_martingale μ ℱ M hM hM2 _ _
      (hτ (Nat.le_succ N)) (H N) (hH N) C (hb N))
    have he : elementaryMartingaleProcess M τ H (N+1) =
        elementaryMartingaleProcess M τ H N + elementaryMartingaleSegment M (τ N) (τ (N+1)) (H N) := by
      funext t ω
      exact Finset.sum_range_succ _ N
    rw [he]
    exact h

theorem elementaryMartingaleProcess_continuous {Ω ι : Type*}
    [LinearOrder ι] [TopologicalSpace ι] [OrderClosedTopology ι]
    (M : ι → Ω → ℝ) (hM : ∀ ω, Continuous (fun t => M t ω))
    (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    Continuous (fun t => elementaryMartingaleProcess M τ H N t ω) := by
  apply continuous_finsetSum
  intro k hk
  exact elementaryMartingaleSegment_continuous M hM _ _ (H k) ω

theorem elementaryMartingaleProcess_terminal {Ω ι : Type*} [LinearOrder ι]
    (M : ι → Ω → ℝ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) :
    elementaryMartingaleProcess M τ H N (τ N) ω=elementaryMartingaleIntegral M τ H N ω := by
  apply Finset.sum_congr rfl
  intro k hk
  have hkN := Finset.mem_range.mp hk
  simp only [elementaryMartingaleSegment,min_eq_right (hτ (show k+1 ≤ N by omega)),
    min_eq_right (hτ (Nat.le_of_lt hkN))]

end
end LSV
