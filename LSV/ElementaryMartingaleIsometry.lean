import LSV.QuadraticPartitionOrthogonality
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Multiplication by a bounded measurable real function preserves L2. -/
theorem memLp_two_bounded_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f H : Ω → ℝ) (hf : MemLp f 2 μ)
    (hH : AEStronglyMeasurable H μ) (C : ℝ) (hb : ∀ ω, |H ω| ≤ C) :
    MemLp (fun ω => H ω * f ω) 2 μ := by
  apply (hf.norm.const_mul C).mono' (hH.mul hf.aestronglyMeasurable)
  exact ae_of_all _ (fun ω => by
    change |H ω * f ω| ≤ C * |f ω|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hb ω) (abs_nonneg _))

/-- The compensator is integrable whenever M is L2 and M²-A is a martingale. -/
theorem martingale_compensator_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ) (t : ι) :
    Integrable (A t) μ := by
  have h : Integrable (fun ω => (M t ω)^2-((M t ω)^2-A t ω)) μ :=
    (hM2 t).integrable_sq.sub (hQ.integrable t)
  simpa only [sub_sub_cancel] using h

/-- A bounded coefficient known at the start of an increment preserves its
zero conditional mean. This is the elementary stochastic-integral step. -/
theorem martingale_bounded_increment_condExp {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (hM2 : ∀ t, MemLp (M t) 2 μ)
    (s t : ι) (hst : s≤t) (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hb : ∀ ω, |H ω| ≤ C) :
    condExp (ℱ s) μ (fun ω => H ω*(M t ω-M s ω)) =ᵐ[μ] (fun _ => 0) := by
  have hi := memLp_two_bounded_mul μ _ H ((hM2 t).sub (hM2 s))
    (hH.mono (ℱ.le s)).aestronglyMeasurable C hb
  have hp := condExp_mul_of_stronglyMeasurable_left hH
    (hi.integrable (by norm_num)) ((hM.integrable t).sub (hM.integrable s))
  have hz := martingale_increment_condExp_zero μ ℱ M hM s t hst
  filter_upwards [hp,hz] with ω hp hz
  change condExp (ℱ s) μ (fun ω => H ω*(M t ω-M s ω)) ω =
    H ω*condExp (ℱ s) μ (fun ω => M t ω-M s ω) ω at hp
  rw [hp,hz,mul_zero]

/-- Exact one-step isometry, derived from the conditional quadratic identity. -/
theorem martingale_bounded_increment_isometry {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (s t : ι) (hst : s≤t)
    (H : Ω → ℝ) (hH : StronglyMeasurable[ℱ s] H)
    (C : ℝ) (hC : 0≤C) (hb : ∀ ω, |H ω| ≤ C) :
    (∫ ω, (H ω*(M t ω-M s ω))^2 ∂μ) =
      ∫ ω, (H ω)^2*(A t ω-A s ω) ∂μ := by
  have hH0 : AEStronglyMeasurable H μ := (hH.mono (ℱ.le s)).aestronglyMeasurable
  have hHb (ω : Ω) : |(H ω)^2|≤C^2 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hC).mpr (hb ω)
  have hAi := fun u => martingale_compensator_integrable μ ℱ M A hM2 hQ u
  have hAi' : Integrable (fun ω => A t ω-A s ω) μ := (hAi t).sub (hAi s)
  have hsq : Integrable (fun ω => (M t ω-M s ω)^2) μ :=
    ((hM2 t).sub (hM2 s)).integrable_sq
  have hR : Integrable (fun ω => (M t ω-M s ω)^2-(A t ω-A s ω)) μ := hsq.sub hAi'
  have hprod : Integrable (fun ω => (H ω)^2*((M t ω-M s ω)^2-(A t ω-A s ω))) μ :=
    hR.bdd_mul (hH0.pow 2) (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hHb ω))
  have hce := condExp_mul_of_stronglyMeasurable_left (hH.pow 2) hprod hR
  have hz := martingale_quadratic_increment_condExp_zero μ ℱ M A hM hQ hM2 s t hst
  have hzero : (∫ ω, (H ω)^2*((M t ω-M s ω)^2-(A t ω-A s ω)) ∂μ)=0 := by
    rw [← integral_condExp (ℱ.le s)]
    calc
      _ = ∫ ω, (0:ℝ) ∂μ := integral_congr_ae (by
        filter_upwards [hce,hz] with ω he hz
        change condExp (ℱ s) μ (fun ω => (H ω)^2*((M t ω-M s ω)^2-(A t ω-A s ω))) ω =
          (H ω)^2*condExp (ℱ s) μ (fun ω => (M t ω-M s ω)^2-(A t ω-A s ω)) ω at he
        rw [he,hz,mul_zero])
      _ = 0 := integral_zero _ _
  have hleft : Integrable (fun ω => (H ω*(M t ω-M s ω))^2) μ :=
    (memLp_two_bounded_mul μ _ H ((hM2 t).sub (hM2 s)) hH0 C hb).integrable_sq
  have hright : Integrable (fun ω => (H ω)^2*(A t ω-A s ω)) μ :=
    hAi'.bdd_mul (hH0.pow 2) (ae_of_all _ (fun ω => by simpa only [Real.norm_eq_abs] using hHb ω))
  have he : (fun ω => (H ω)^2*((M t ω-M s ω)^2-(A t ω-A s ω))) =
    (fun ω => (H ω*(M t ω-M s ω))^2-(H ω)^2*(A t ω-A s ω)) := by funext ω; ring
  rw [he,integral_sub hleft hright] at hzero
  exact sub_eq_zero.mp hzero

/-- Terminal value of an elementary predictable integral on a deterministic grid. -/
def elementaryMartingaleIntegral {Ω ι : Type*} (M : ι → Ω → ℝ)
    (τ : ℕ → ι) (H : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ k∈Finset.range N, H k ω*(M (τ (k+1)) ω-M (τ k) ω)

/-- Itô isometry for actual elementary integrals. Coefficients may be random,
but must be known at the left endpoint; orthogonality is proved, not assumed. -/
theorem elementaryMartingaleIntegral_isometry {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω => (M t ω)^2-A t ω) ℱ μ)
    (hM2 : ∀ t, MemLp (M t) 2 μ) (τ : ℕ → ι) (hτ : Monotone τ)
    (H : ℕ → Ω → ℝ) (N : ℕ) (hH : ∀ k<N, StronglyMeasurable[ℱ (τ k)] (H k))
    (C : ℝ) (hC : 0≤C) (hb : ∀ k<N, ∀ ω, |H k ω|≤C) :
    (∫ ω, (elementaryMartingaleIntegral M τ H N ω)^2 ∂μ) =
      ∑ k∈Finset.range N, ∫ ω, (H k ω)^2*(A (τ (k+1)) ω-A (τ k) ω) ∂μ := by
  let X := fun k ω => H k ω*(M (τ (k+1)) ω-M (τ k) ω)
  have hX (k : ℕ) (hk : k<N) : MemLp (X k) 2 μ :=
    memLp_two_bounded_mul μ _ (H k) ((hM2 _).sub (hM2 _))
      ((hH k hk).mono (ℱ.le _)).aestronglyMeasurable C (hb k hk)
  have ha (k : ℕ) (hk : k<N) : StronglyMeasurable[ℱ (τ (k+1))] (X k) :=
    ((hH k hk).mono (ℱ.mono (hτ (Nat.le_succ k)))).mul
      ((hM.stronglyMeasurable _).sub ((hM.stronglyMeasurable _).mono (ℱ.mono (hτ (Nat.le_succ k)))))
  have hz (k : ℕ) (hk : k<N) : condExp (ℱ (τ k)) μ (X k)=ᵐ[μ] (fun _ => 0) :=
    martingale_bounded_increment_condExp μ ℱ M hM hM2 _ _ (hτ (Nat.le_succ k))
      (H k) (hH k hk) C (hb k hk)
  unfold elementaryMartingaleIntegral
  rw [integral_sq_sum_of_orthogonal μ X N hX (conditional_zero_partition_orthogonal μ ℱ τ hτ X N hX ha hz)]
  apply Finset.sum_congr rfl
  intro k hk
  exact martingale_bounded_increment_isometry μ ℱ M A hM hQ hM2 _ _
    (hτ (Nat.le_succ k)) (H k) (hH k (Finset.mem_range.mp hk)) C hC (hb k (Finset.mem_range.mp hk))

end
end LSV
