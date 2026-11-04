import LSV.KilledKernelDefectComparison

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- The transition is killed at its destination. Its source is restricted
separately by the living measure. -/
def gridSurvivalKernel (κ : ℕ → Kernel X X) (D : ℕ → Set X)
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) : Kernel X X :=
  (κ n).restrict (hD (n+1))

instance gridSurvivalKernel_finite (κ : ℕ → Kernel X X)
    [∀ n, IsFiniteKernel (κ n)] (D : ℕ → Set X)
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    IsFiniteKernel (gridSurvivalKernel κ D hD n) := by
  unfold gridSurvivalKernel
  infer_instance

theorem gridSurvivalKernel_subMarkov (κ : ℕ → Kernel X X)
    (hκ : ∀ n x, κ n x univ ≤ 1) (D : ℕ → Set X)
    (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) (x : X) :
    gridSurvivalKernel κ D hD n x univ ≤ 1 := by
  change ((κ n x).restrict (D (n+1))) univ ≤ 1
  simpa only [Measure.restrict_apply_univ] using
    (measure_mono (subset_univ (D (n+1)))).trans (hκ n x)

theorem kernel_restrict_comp_measure (κ : Kernel X X) (μ : Measure X)
    (D : Set X) (hD : MeasurableSet D) :
    κ.restrict hD ∘ₘ μ = (κ ∘ₘ μ).restrict D := by
  ext A hA
  rw [Measure.bind_apply hA (κ.restrict hD).aemeasurable,
    Measure.restrict_apply hA, Measure.bind_apply (hA.inter hD) κ.aemeasurable]
  simp only [Kernel.restrict_apply', hA]

/-- Equality of the two concrete constructions of grid killing: either
restrict each law after the step or use the destination-killed kernel. -/
theorem gridKilledLaw_survivalKernel (κ : ℕ → Kernel X X)
    (μ₀ : Measure X) (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    gridKilledLaw (gridSurvivalKernel κ D hD) (μ₀.restrict (D 0))
      (fun _ => univ) n = gridKilledLaw κ μ₀ D n := by
  induction n with
  | zero => simp only [gridKilledLaw, Measure.restrict_univ]
  | succ n ih =>
    simp only [gridKilledLaw, Measure.restrict_univ, ih, gridSurvivalKernel,
      kernel_restrict_comp_measure]

/-- The one-step positive discrepancy uses only the reference measure
inside the previous survival domain and is measured inside the next domain.
In particular it does not compare a localized transition outside that domain. -/
def localKernelPositiveDefect (κ : ℕ → Kernel X X) (q : ℕ → Measure X)
    (D : ℕ → Set X) (n : ℕ) : Measure X :=
  (κ n ∘ₘ (q n).restrict (D n)).restrict (D (n+1)) -
    (q (n+1)).restrict (D (n+1))

theorem localKernelPositiveDefect_eq (κ : ℕ → Kernel X X) (q : ℕ → Measure X)
    (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    kernelPositiveDefect (gridSurvivalKernel κ D hD)
      (fun k => (q k).restrict (D k)) n = localKernelPositiveDefect κ q D n := by
  simp only [kernelPositiveDefect, gridSurvivalKernel, kernel_restrict_comp_measure,
    localKernelPositiveDefect]

/-- Quantitative comparison with the restricted reference curve. The left
side is the actual positive excess of the recursively constructed living
law, and the right side is a sum of explicit local adjoint discrepancies. -/
theorem gridKilledLaw_local_excess_bound
    (κ : ℕ → Kernel X X) [∀ n, IsFiniteKernel (κ n)]
    (hκ : ∀ n x, κ n x univ ≤ 1)
    (q : ℕ → Measure X) [∀ n, IsFiniteMeasure (q n)]
    (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    (gridKilledLaw κ (q 0) D n - (q n).restrict (D n)) univ ≤
      ∑ k ∈ Finset.range n, localKernelPositiveDefect κ q D k univ := by
  have h := gridKilledLaw_excess_bound_subMarkov (gridSurvivalKernel κ D hD)
    (gridSurvivalKernel_subMarkov κ hκ D hD)
    (fun k => (q k).restrict (D k)) (fun _ => univ) n
  simpa only [gridKilledLaw_survivalKernel, localKernelPositiveDefect_eq] using h

/-- Repeating destination killing in the law recursion has no effect. -/
theorem gridKilledLaw_survivalKernel_same_domains (κ : ℕ → Kernel X X)
    (μ₀ : Measure X) (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    gridKilledLaw (gridSurvivalKernel κ D hD) μ₀ D n =
      gridKilledLaw κ μ₀ D n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gridKilledLaw, ih, gridSurvivalKernel, kernel_restrict_comp_measure,
      Measure.restrict_restrict (hD (n+1)), inter_self]

/-- Destination-only discrepancy. The input reference density remains
smooth across the survival boundary. The transition should agree with the
unlocalized generator in a strictly larger region in applications. -/
def destinationKernelPositiveDefect (κ : ℕ → Kernel X X) (q : ℕ → Measure X)
    (D : ℕ → Set X) (n : ℕ) : Measure X :=
  (κ n ∘ₘ q n).restrict (D (n+1)) - q (n+1)

/-- A second genuine comparison avoids imposing a sharp source cutoff on
the reference curve. Only the destinations of its one-step discrepancies
are restricted. The chain on the left is still killed at every grid time. -/
theorem gridKilledLaw_destination_excess_bound
    (κ : ℕ → Kernel X X) [∀ n, IsFiniteKernel (κ n)]
    (hκ : ∀ n x, κ n x univ ≤ 1)
    (q : ℕ → Measure X) [∀ n, IsFiniteMeasure (q n)]
    (D : ℕ → Set X) (hD : ∀ n, MeasurableSet (D n)) (n : ℕ) :
    (gridKilledLaw κ (q 0) D n - q n) univ ≤
      ∑ k ∈ Finset.range n, destinationKernelPositiveDefect κ q D k univ := by
  have h := gridKilledLaw_excess_bound_subMarkov (gridSurvivalKernel κ D hD)
    (gridSurvivalKernel_subMarkov κ hκ D hD) q D n
  simpa only [gridKilledLaw_survivalKernel_same_domains, kernelPositiveDefect,
    gridSurvivalKernel, kernel_restrict_comp_measure, destinationKernelPositiveDefect] using h

/-- If both one-step measures have densities, their positive defect is
exactly the positive density discrepancy. This is the analytic quantity
which must tend to zero; a weak Taylor estimate alone does not supply it. -/
theorem positive_measure_defect_density_mass
    (μ ν m : Measure X) [IsFiniteMeasure ν]
    (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hμ : μ = m.withDensity f) (hν : ν = m.withDensity g) :
    (μ - ν) univ = ∫⁻ x, f x - g x ∂m := by
  have : IsFiniteMeasure (m.withDensity g) := hν ▸ inferInstance
  rw [hμ, hν, ← Measure.withDensity_sub hf hg,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rfl

end
end LSV
