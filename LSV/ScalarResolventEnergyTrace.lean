import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

/-- One-dimensional kernel of (1 - d²/dx²)^(-1). The Green identity is
separate from the bounded-kernel trace argument proved here. -/
def scalarResolventKernel (x : ℝ) : ℝ := Real.exp (-|x|) / 2

theorem scalarResolventKernel_continuous : Continuous scalarResolventKernel :=
  (Real.continuous_exp.comp continuous_abs.neg).div_const 2

theorem scalarResolventKernel_bounds (x : ℝ) :
    0 ≤ scalarResolventKernel x ∧ scalarResolventKernel x ≤ 1/2 := by
  constructor
  · exact div_nonneg (Real.exp_pos _).le (by norm_num)
  · exact div_le_div_of_nonneg_right
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x))) (by norm_num)

/-- A bounded continuous kernel, so its pairing with arbitrary probability
measures is defined without density, spatial moments, or compact support. -/
def scalarResolventPairKernel : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => scalarResolventKernel (z.1-z.2))
    (scalarResolventKernel_continuous.comp (continuous_fst.sub continuous_snd))
    (1/2) (fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (scalarResolventKernel_bounds _).1]
      exact (scalarResolventKernel_bounds _).2)

def scalarResolventPairing (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  ∫ z, scalarResolventPairKernel z ∂(μ.prod ν : Measure (ℝ × ℝ))

theorem scalarResolventPairing_continuous :
    Continuous (fun μν : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      scalarResolventPairing μν.1 μν.2) :=
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    scalarResolventPairKernel).comp ProbabilityMeasure.continuous_prod

theorem scalarResolventPairing_symm (μ ν : ProbabilityMeasure ℝ) :
    scalarResolventPairing μ ν = scalarResolventPairing ν μ := by
  unfold scalarResolventPairing
  rw [← ProbabilityMeasure.prod_swap μ ν]
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable measurable_swap
      scalarResolventPairKernel.continuous.stronglyMeasurable]
  apply integral_congr_ae
  exact ae_of_all _ (fun z => by
    change scalarResolventKernel (z.1-z.2) = scalarResolventKernel (z.2-z.1)
    simp only [scalarResolventKernel, abs_sub_comm])

/-- The kernel quadratic expression for the difference of two laws.
Nonnegativity and its dissipation identity are separate obligations. -/
def scalarResolventEnergy (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  scalarResolventPairing μ μ + scalarResolventPairing ν ν -
    scalarResolventPairing μ ν - scalarResolventPairing ν μ

theorem scalarResolventEnergy_self (μ : ProbabilityMeasure ℝ) :
    scalarResolventEnergy μ μ = 0 := by
  unfold scalarResolventEnergy
  ring

theorem scalarResolventEnergy_continuous :
    Continuous (fun μν : ProbabilityMeasure ℝ × ProbabilityMeasure ℝ =>
      scalarResolventEnergy μν.1 μν.2) := by
  exact ((scalarResolventPairing_continuous.comp (continuous_fst.prodMk continuous_fst)).add
    (scalarResolventPairing_continuous.comp (continuous_snd.prodMk continuous_snd))).sub
      scalarResolventPairing_continuous |>.sub
        (scalarResolventPairing_continuous.comp (continuous_snd.prodMk continuous_fst))

/-- Narrow convergence to the same initial law forces the kernel energy
to zero. In particular the common initial law is allowed to be a Dirac mass.
No claim about derivatives of the curves is needed for this initial trace. -/
theorem scalarResolventEnergy_tendsto_zero {ι : Type*} {l : Filter ι}
    (μ ν : ι → ProbabilityMeasure ℝ) (ζ : ProbabilityMeasure ℝ)
    (hμ : Tendsto μ l (𝓝 ζ)) (hν : Tendsto ν l (𝓝 ζ)) :
    Tendsto (fun i => scalarResolventEnergy (μ i) (ν i)) l (𝓝 0) := by
  have hh := scalarResolventEnergy_continuous.continuousAt.tendsto.comp
    (hμ.prodMk_nhds hν)
  simpa only [Function.comp_def, scalarResolventEnergy_self] using hh

/-- Two narrowly continuous curves with the same initial probability
therefore have vanishing initial energy, without any initial L2 hypothesis. -/
theorem scalarResolventEnergy_initial_trace
    (μ ν : ℝ → ProbabilityMeasure ℝ) (hμ : ContinuousAt μ 0) (hν : ContinuousAt ν 0)
    (hzero : μ 0 = ν 0) :
    Tendsto (fun t => scalarResolventEnergy (μ t) (ν t)) (𝓝 0) (𝓝 0) := by
  apply scalarResolventEnergy_tendsto_zero μ ν (μ 0) hμ.tendsto
  simpa only [hzero] using hν.tendsto

end
end LSV
