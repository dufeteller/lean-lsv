import LSV.ConstructedStrongDensityLimit
import LSV.Classical.MixedFluxModelIdentity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve}

/-- A bundle of the already constructed strong limit, containing no weak
PDE, flux convergence or stochastic solution as an assumption. -/
structure StrongDensityLimit (S : ClassicalSelectedFiniteDensitySequence g) where
  index : ℕ → ℕ
  strict_index : StrictMono index
  density : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))
  strong : Tendsto (S.densityL1 ∘ index) atTop (𝓝 density)
  nonnegative : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ density w
  support : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), w.1 ∉ Ioc 0 g.T → density w=0
  mass : (∫ w, density w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T

/-- Every selected family has such a bundle by the proved extraction;
it is not supplied as input data for existence of the finite systems. -/
theorem strong_density_limit_exists (S : ClassicalSelectedFiniteDensitySequence g) (hg : g.SmoothFactorTimeProfile) :
    Nonempty (S.StrongDensityLimit) := by
  obtain ⟨f,hf,p,hlim,_,_,hpos,hsupp,hmass⟩ := S.density_positive_strong_ae_subsequence hg
  exact ⟨⟨f,hf,p,hlim,hpos,hsupp,hmass⟩⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
