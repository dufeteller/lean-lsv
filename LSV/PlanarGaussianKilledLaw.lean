import LSV.PlanarGaussianTower
import LSV.LocalKilledKernelDefectComparison

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Survival of the actual Gaussian chain through index n. -/
def planarGaussianGridAlive (D : ℕ → Set (ℝ × ℝ)) (n : ℕ) :
    Set (ℕ → ℝ × ℝ) := {z | ∀ k ≤ n, z k ∈ D k}

def planarGaussianPrefixAlive (D : ℕ → Set (ℝ × ℝ)) (n : ℕ) :
    Set ((i : Finset.Iic n) → ℝ × ℝ) := {z | ∀ k : Finset.Iic n, z k ∈ D k.val}

theorem planarGaussianGridAlive_measurable (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    MeasurableSet (planarGaussianGridAlive D n) := by
  unfold planarGaussianGridAlive
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun k : ℕ => MeasurableSet.iInter (fun _ : k ≤ n =>
    (measurable_pi_apply k) (hD k)))

theorem planarGaussianPrefixAlive_measurable (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    MeasurableSet (planarGaussianPrefixAlive D n) := by
  unfold planarGaussianPrefixAlive
  simp only [ofPred_forall]
  exact MeasurableSet.iInter (fun k : Finset.Iic n => (measurable_pi_apply k) (hD k.val))

theorem planarGaussianGridAlive_prefix (D : ℕ → Set (ℝ × ℝ))
    (n : ℕ) (z : ℕ → ℝ × ℝ) :
    z ∈ planarGaussianGridAlive D n ↔ frestrictLe n z ∈ planarGaussianPrefixAlive D n := by
  constructor
  · intro hz k
    exact hz k (Finset.mem_Iic.mp k.2)
  · intro hz k hk
    exact hz ⟨k,Finset.mem_Iic.mpr hk⟩

theorem planarGaussianGridAlive_zero (D : ℕ → Set (ℝ × ℝ)) :
    planarGaussianGridAlive D 0 = (fun z : ℕ → ℝ × ℝ => z 0) ⁻¹' D 0 := by
  ext z
  simp only [planarGaussianGridAlive, mem_ofPred_eq, Nat.le_zero, forall_eq,
    mem_preimage]

theorem planarGaussianGridAlive_succ (D : ℕ → Set (ℝ × ℝ)) (n : ℕ) :
    planarGaussianGridAlive D (n+1) = planarGaussianGridAlive D n ∩
      (fun z : ℕ → ℝ × ℝ => z (n+1)) ⁻¹' D (n+1) := by
  ext z
  constructor
  · intro hz
    exact ⟨fun k hk => hz k (hk.trans (Nat.le_succ n)), hz (n+1) le_rfl⟩
  · rintro ⟨hz,hn⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hk'
    · exact hn
    · exact hz k (Nat.lt_succ_iff.mp hk')

/-- A living marginal obtained by restricting the actual trajectory law
by its whole finite survival history, then evaluating its current position. -/
def planarGaussianKilledMarginal (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (D : ℕ → Set (ℝ × ℝ)) (n : ℕ) :
    Measure (ℝ × ℝ) :=
  ((planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)).restrict
    (planarGaussianGridAlive D n)).map (fun z => z n)

theorem planarGaussianKilledMarginal_zero (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, MeasurableSet (D n)) :
    planarGaussianKilledMarginal d μ₀ D 0 = (μ₀ : Measure (ℝ × ℝ)).restrict (D 0) := by
  rw [planarGaussianKilledMarginal, planarGaussianGridAlive_zero,
    ← Measure.restrict_map (measurable_pi_apply 0) (hD 0)]
  change (planarGaussianMarginal d μ₀ 0 : Measure (ℝ × ℝ)).restrict (D 0) = _
  rw [planarGaussianMarginal_zero]

/-- The killed recursion follows from the conditional tower of the genuine
Gaussian-chain law. It is not imposed as a Markov-property hypothesis. -/
theorem planarGaussianKilledMarginal_succ (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    planarGaussianKilledMarginal d μ₀ D (n+1) =
      ((d n).kernel ∘ₘ planarGaussianKilledMarginal d μ₀ D n).restrict (D (n+1)) := by
  let P := (planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ))
  ext A hA
  let B := A ∩ D (n+1)
  have hB : MeasurableSet B := hA.inter (hD (n+1))
  let F : (((i : Finset.Iic n) → ℝ × ℝ) × (ℝ × ℝ)) → ℝ≥0∞ := fun w =>
    (planarGaussianPrefixAlive D n).indicator (fun _ => 1) w.1 *
      B.indicator (fun _ => 1) w.2
  have hF : Measurable F :=
    ((measurable_const.indicator (planarGaussianPrefixAlive_measurable D hD n)).comp
      measurable_fst).mul ((measurable_const.indicator hB).comp measurable_snd)
  have ht := planarGaussian_lintegral_next d μ₀ n F hF
  have hl : (∫⁻ z, F (frestrictLe n z,z (n+1)) ∂P) =
      planarGaussianKilledMarginal d μ₀ D (n+1) A := by
    rw [planarGaussianKilledMarginal, Measure.map_apply (measurable_pi_apply (n+1)) hA,
      Measure.restrict_apply ((measurable_pi_apply (n+1)) hA)]
    have hind := lintegral_indicator_const (μ := P)
      (((measurable_pi_apply (n+1)) hA).inter (planarGaussianGridAlive_measurable D hD (n+1))) (1 : ℝ≥0∞)
    simp only [one_mul] at hind
    rw [← hind]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ planarGaussianGridAlive D n <;>
      by_cases hza : z (n+1) ∈ A <;> by_cases hzd : z (n+1) ∈ D (n+1) <;>
      simp [F, B, ← planarGaussianGridAlive_prefix,
        planarGaussianGridAlive_succ, hz,hza,hzd]
  have hr : (∫⁻ z, ∫⁻ y, F (frestrictLe n z,y) ∂(d n).kernel (z n) ∂P) =
      ((d n).kernel ∘ₘ planarGaussianKilledMarginal d μ₀ D n).restrict (D (n+1)) A := by
    rw [Measure.restrict_apply hA, Measure.bind_apply hB (d n).kernel.aemeasurable,
      planarGaussianKilledMarginal, lintegral_map (Kernel.measurable_coe _ hB)
        (measurable_pi_apply n), ← lintegral_indicator (planarGaussianGridAlive_measurable D hD n)]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ planarGaussianGridAlive D n
    · have hp := (planarGaussianGridAlive_prefix D n z).mp hz
      simp [F, hp, hz, lintegral_indicator_const hB, B]
    · have hp := mt (planarGaussianGridAlive_prefix D n z).mpr hz
      simp [F, hp, hz]
  exact hl.symm.trans (ht.trans hr)

/-- Identification with the concrete recursion used in the defect
comparison. The same Gaussian-chain law and its complete survival event
occur on the left. -/
theorem planarGaussianKilledMarginal_eq_gridKilledLaw (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (D : ℕ → Set (ℝ × ℝ))
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    planarGaussianKilledMarginal d μ₀ D n =
      gridKilledLaw (fun k => (d k).kernel) (μ₀ : Measure (ℝ × ℝ)) D n := by
  induction n with
  | zero => exact planarGaussianKilledMarginal_zero d μ₀ D hD
  | succ n ih => rw [planarGaussianKilledMarginal_succ d μ₀ D hD, ih]; rfl

/-- The quantitative defect comparison now applies to survival under the
actual Gaussian trajectory law, not just an auxiliary measure recursion. -/
theorem planarGaussianKilledMarginal_destination_excess_bound
    (d : ℕ → PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (q : ℕ → ProbabilityMeasure (ℝ × ℝ)) (hq0 : q 0 = μ₀)
    (D : ℕ → Set (ℝ × ℝ)) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    (planarGaussianKilledMarginal d μ₀ D n - (q n : Measure (ℝ × ℝ))) univ ≤
      ∑ k ∈ Finset.range n,
        destinationKernelPositiveDefect (fun j => (d j).kernel)
          (fun j => (q j : Measure (ℝ × ℝ))) D k univ := by
  rw [planarGaussianKilledMarginal_eq_gridKilledLaw d μ₀ D hD, ← hq0]
  exact gridKilledLaw_destination_excess_bound (fun j => (d j).kernel)
    (fun j z => by simp) (fun j => (q j : Measure (ℝ × ℝ))) D hD n

end
end LSV
