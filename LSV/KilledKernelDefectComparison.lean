import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.SubFinite
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- A genuine grid-killed chain: initial restriction, followed by actual
kernel transitions and restriction to the next survival domain. -/
def gridKilledLaw (κ : ℕ→Kernel X X) (μ₀ : Measure X) (D : ℕ→Set X) : ℕ→Measure X
  | 0=>μ₀.restrict (D 0)
  | n+1=>(κ n ∘ₘ gridKilledLaw κ μ₀ D n).restrict (D (n+1))

/-- The positive part of the actual one-step discrepancy of a reference
curve. This is computed from the kernel and the curve, not supplied as an
assumed comparison or an unspecified residual. -/
def kernelPositiveDefect (κ : ℕ→Kernel X X) (q : ℕ→Measure X) (n : ℕ) : Measure X :=
  (κ n ∘ₘ (q n))-q (n+1)

/-- Transport of the concrete positive one-step defects by the same kernels. -/
def transportedKernelDefects (κ : ℕ→Kernel X X) (q : ℕ→Measure X) : ℕ→Measure X
  | 0=>0
  | n+1=>(κ n ∘ₘ transportedKernelDefects κ q n)+kernelPositiveDefect κ q n

theorem kernel_comp_mono_measure (κ : Kernel X X) {μ ν : Measure X} (h : μ≤ν) :
    κ ∘ₘ μ≤κ ∘ₘ ν := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.bind_apply hA κ.aemeasurable,Measure.bind_apply hA κ.aemeasurable]
  exact lintegral_mono' h le_rfl

instance gridKilledLaw_finite (κ : ℕ→Kernel X X) [∀n,IsFiniteKernel (κ n)]
    (μ₀ : Measure X) [IsFiniteMeasure μ₀] (D : ℕ→Set X) (n : ℕ) :
    IsFiniteMeasure (gridKilledLaw κ μ₀ D n) := by
  induction n with
  | zero=>change IsFiniteMeasure (μ₀.restrict (D 0)); infer_instance
  | succ n ih=>
    have :=ih
    change IsFiniteMeasure ((κ n ∘ₘ gridKilledLaw κ μ₀ D n).restrict (D (n+1)))
    infer_instance

instance kernelPositiveDefect_finite (κ : ℕ→Kernel X X) [∀n,IsFiniteKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (n : ℕ) : IsFiniteMeasure (kernelPositiveDefect κ q n) := by
  unfold kernelPositiveDefect
  infer_instance

instance transportedKernelDefects_finite (κ : ℕ→Kernel X X) [∀n,IsFiniteKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (n : ℕ) : IsFiniteMeasure (transportedKernelDefects κ q n) := by
  induction n with
  | zero=>change IsFiniteMeasure (0:Measure X); infer_instance
  | succ n ih=>
    have :=ih
    change IsFiniteMeasure ((κ n ∘ₘ transportedKernelDefects κ q n)+kernelPositiveDefect κ q n)
    infer_instance

theorem kernelPositiveDefect_domination (κ : ℕ→Kernel X X) [∀n,IsFiniteKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (n : ℕ) :
    κ n ∘ₘ (q n)≤(q (n+1))+kernelPositiveDefect κ q n := by
  have hh:κ n ∘ₘ (q n)≤kernelPositiveDefect κ q n+q (n+1):=
    Measure.sub_le_iff_le_add.mp le_rfl
  simpa only [add_comm] using hh

/-- Derived comparison for the killed chain. No domination of a killed law
by the reference is assumed; the entire possible excess is transported from
explicit one-step defects. -/
theorem gridKilledLaw_le_reference_add_defects
    (κ : ℕ→Kernel X X) [∀n,IsFiniteKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (D : ℕ→Set X) (n : ℕ) :
    gridKilledLaw κ (q 0) D n≤q n+transportedKernelDefects κ q n := by
  induction n with
  | zero=>simpa only [gridKilledLaw,transportedKernelDefects,add_zero] using
      (Measure.restrict_le_self : (q 0).restrict (D 0)≤q 0)
  | succ n ih=>
    calc
      _≤κ n ∘ₘ gridKilledLaw κ (q 0) D n:=Measure.restrict_le_self
      _≤κ n ∘ₘ (q n+transportedKernelDefects κ q n):=kernel_comp_mono_measure _ ih
      _=(κ n ∘ₘ (q n))+(κ n ∘ₘ transportedKernelDefects κ q n):=Measure.comp_add
      _≤((q (n+1))+kernelPositiveDefect κ q n)+
          (κ n ∘ₘ transportedKernelDefects κ q n):=
        add_le_add (kernelPositiveDefect_domination κ q n) le_rfl
      _=(q (n+1))+transportedKernelDefects κ q (n+1):=by
        simp only [transportedKernelDefects]
        ac_rfl

/-- Markov transitions do not amplify the total accumulated defect.
The identity is exact for the constructed transported error measure. -/
theorem transportedKernelDefects_mass
    (κ : ℕ→Kernel X X) [∀n,IsMarkovKernel (κ n)]
    (q : ℕ→Measure X) (n : ℕ) :
    transportedKernelDefects κ q n univ=∑k∈Finset.range n,kernelPositiveDefect κ q k univ := by
  induction n with
  | zero=>simp [transportedKernelDefects]
  | succ n ih=>simp [transportedKernelDefects,Measure.add_apply,ih,Finset.sum_range_succ]

/-- Sub-Markov transitions contract mass; the premise is exactly the
pointwise sub-probability property of the kernel, not a comparison of laws. -/
theorem subMarkov_comp_mass_le (κ : Kernel X X) (μ : Measure X)
    (hκ : ∀ x, κ x univ ≤ 1) : (κ ∘ₘ μ) univ ≤ μ univ := by
  rw [Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
  calc
    _ ≤ ∫⁻ x, (1 : ℝ≥0∞) ∂μ := lintegral_mono hκ
    _ = _ := by simp

/-- Actual positive discrepancies accumulate at most additively for
sub-Markov kernels, including kernels killed at the next grid time. -/
theorem transportedKernelDefects_mass_le
    (κ : ℕ → Kernel X X) (hκ : ∀ n x, κ n x univ ≤ 1)
    (q : ℕ → Measure X) (n : ℕ) :
    transportedKernelDefects κ q n univ ≤
      ∑ k ∈ Finset.range n, kernelPositiveDefect κ q k univ := by
  induction n with
  | zero => simp [transportedKernelDefects]
  | succ n ih =>
    rw [transportedKernelDefects, Measure.add_apply, Finset.sum_range_succ]
    exact add_le_add ((subMarkov_comp_mass_le _ _ (hκ n)).trans ih) le_rfl

/-- The positive excess bound for finite reference measures and
sub-Markov transitions. No initial moment or desired domination is assumed. -/
theorem gridKilledLaw_excess_bound_subMarkov
    (κ : ℕ → Kernel X X) [∀ n, IsFiniteKernel (κ n)]
    (hκ : ∀ n x, κ n x univ ≤ 1)
    (q : ℕ → Measure X) [∀ n, IsFiniteMeasure (q n)]
    (D : ℕ → Set X) (n : ℕ) :
    (gridKilledLaw κ (q 0) D n - q n) univ ≤
      ∑ k ∈ Finset.range n, kernelPositiveDefect κ q k univ := by
  have he : gridKilledLaw κ (q 0) D n - q n ≤ transportedKernelDefects κ q n :=
    Measure.sub_le_iff_le_add.mpr (by
      simpa only [add_comm] using gridKilledLaw_le_reference_add_defects κ q D n)
  exact (he univ).trans (transportedKernelDefects_mass_le κ hκ q n)

/-- In particular, the positive excess of a killed marginal is bounded by
the sum of genuine positive one-step discrepancies. -/
theorem gridKilledLaw_excess_bound
    (κ : ℕ→Kernel X X) [∀n,IsMarkovKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (D : ℕ→Set X) (n : ℕ) :
    (gridKilledLaw κ (q 0) D n-q n) univ≤
      ∑k∈Finset.range n,kernelPositiveDefect κ q k univ := by
  have he : gridKilledLaw κ (q 0) D n-q n≤transportedKernelDefects κ q n:=
    Measure.sub_le_iff_le_add.mpr (by
      simpa only [add_comm] using gridKilledLaw_le_reference_add_defects κ q D n)
  exact (he univ).trans_eq (transportedKernelDefects_mass κ q n)

/-- A measurable set version makes the residual needed for a continuous-time
comparison precise. No regularity of the initial probability is used. -/
theorem gridKilledLaw_set_bound
    (κ : ℕ→Kernel X X) [∀n,IsMarkovKernel (κ n)]
    (q : ℕ→Measure X) [∀n,IsFiniteMeasure (q n)] (D : ℕ→Set X) (n : ℕ) (A : Set X) :
    gridKilledLaw κ (q 0) D n A≤q n A+
      ∑k∈Finset.range n,kernelPositiveDefect κ q k univ := by
  have he:=(gridKilledLaw_le_reference_add_defects κ q D n) A
  rw [Measure.add_apply] at he
  exact he.trans (add_le_add le_rfl ((measure_mono (subset_univ A)).trans_eq
    (transportedKernelDefects_mass κ q n)))

/-- Quantitative bounded-test comparison, derived from the constructed
error measure and its mass contraction. The residual is explicit. -/
theorem gridKilledLaw_lintegral_bound_subMarkov
    (κ : ℕ → Kernel X X) [∀ n, IsFiniteKernel (κ n)]
    (hκ : ∀ n x, κ n x univ ≤ 1)
    (q : ℕ → Measure X) [∀ n, IsFiniteMeasure (q n)]
    (D : ℕ → Set X) (n : ℕ) (f : X → ℝ≥0∞)
    (B : ℝ≥0∞) (hf : ∀ x, f x ≤ B) :
    (∫⁻ x, f x ∂gridKilledLaw κ (q 0) D n) ≤
      (∫⁻ x, f x ∂q n) + B *
        (∑ k ∈ Finset.range n, kernelPositiveDefect κ q k univ) := by
  calc
    _ ≤ ∫⁻ x, f x ∂(q n + transportedKernelDefects κ q n) :=
      lintegral_mono' (gridKilledLaw_le_reference_add_defects κ q D n) le_rfl
    _ = (∫⁻ x, f x ∂q n) + ∫⁻ x, f x ∂transportedKernelDefects κ q n :=
      lintegral_add_measure f _ _
    _ ≤ (∫⁻ x, f x ∂q n) + B * transportedKernelDefects κ q n univ := by
      apply add_le_add le_rfl
      calc
        _ ≤ ∫⁻ x, B ∂transportedKernelDefects κ q n := lintegral_mono hf
        _ = _ := by simp
    _ ≤ _ := by
      gcongr
      exact transportedKernelDefects_mass_le κ hκ q n

end
end LSV
