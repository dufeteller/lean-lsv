import LSV.Classical.WholeSpaceGaussianLocalization
import LSV.Classical.WholeSpaceGaussianGenerator
import LSV.PlanarGenerator

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The closed support of the concrete exit cutoff fits in the outer ball
for the product norm on the plane. -/
theorem spatialSmoothCutoff_tsupport_closedBall (n : ℕ) :
    tsupport (spatialSmoothCutoff n)⊆Metric.closedBall 0 (2*((n:ℝ)+1)) := by
  apply closure_minimal ?_ Metric.isClosed_closedBall
  intro z hz
  have hx : |z.1|<2*((n:ℝ)+1):=lt_of_not_ge (fun h=>hz
    (spatialSmoothCutoff_zero_of_outer n z (Or.inl h)))
  have hy : |z.2|<2*((n:ℝ)+1):=lt_of_not_ge (fun h=>hz
    (spatialSmoothCutoff_zero_of_outer n z (Or.inr h)))
  simpa only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs]
    using (max_le_iff.mpr ⟨hx.le,hy.le⟩)

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- On a test whose support lies in the equality region, the localized
generator is exactly the unlocalized Gaussian generator at every point.
The derivatives outside the test support vanish; no coefficient derivative
is needed for this identity. -/
theorem localizedGaussianGenerator_eq_on_test
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (m : ℕ) (φ : ℝ×ℝ→ℝ)
    (hφ : tsupport φ⊆Metric.closedBall 0 ((m:ℝ)+1))
    (t : ℝ) (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) :
    (C.localizedGaussianField H ε m).generator φ (t,z)=
      C.timeGaussianGenerator ε φ (t,z) := by
  by_cases hz : z∈tsupport φ
  · obtain ⟨hc,hb⟩:=C.localizedGaussianField_eq_on_closedBall ε m t ht z (hφ hz)
    rw [PlanarCoefficientField.generator_formula]
    change C.localizedGaussianDrift ε m 0 (t,z)*partialX φ z+
      C.localizedGaussianDrift ε m 1 (t,z)*partialY φ z+
      C.localizedGaussianCovariance ε m 0 (t,z)*partialX (partialX φ) z/2+
      C.localizedGaussianCovariance ε m 1 (t,z)*partialY (partialX φ) z+
      C.localizedGaussianCovariance ε m 2 (t,z)*partialY (partialY φ) z/2=_
    simp only [hb,hc,timeGaussianGenerator]
    ring
  · have he (i : Fin 5) : spatialDifferentialJet φ i z=0:=
      image_eq_zero_of_notMem_tsupport
        (fun hi=>hz (spatialDifferentialJet_tsupport_subset φ i hi))
    have hx : partialX φ z=0:=he 0
    have hy : partialY φ z=0:=he 1
    have hxx : partialX (partialX φ) z=0:=he 2
    have hxy : partialY (partialX φ) z=0:=he 3
    have hyy : partialY (partialY φ) z=0:=he 4
    rw [(C.localizedGaussianField H ε m).generator_zero_of_notMem_tsupport φ (t,z) hz]
    simp [timeGaussianGenerator,hx,hy,hxx,hxy,hyy]

/-- The exit cutoff n requires localization radius 2n+1: using the same
index for both cutoffs would not give equality on the entire test support. -/
theorem localizedGaussianGenerator_exit_cutoff
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 d.T) (z : ℝ×ℝ) :
    (C.localizedGaussianField H ε (2*n+1)).generator (spatialSmoothCutoff n) (t,z)=
      C.timeGaussianGenerator ε (spatialSmoothCutoff n) (t,z) := by
  apply C.localizedGaussianGenerator_eq_on_test H ε (2*n+1) (spatialSmoothCutoff n) ?_ t ht z
  have hr : ((2*n+1:ℕ):ℝ)+1=2*((n:ℝ)+1):=by push_cast; ring
  rw [hr]
  exact spatialSmoothCutoff_tsupport_closedBall n

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
