import LSV.Classical.WholeSpaceGaussianUniformLocalBudgets
import LSV.PlanarCholeskyLocalBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The explicit triangular diffusion coefficient of the regularised
covariance. This is a coefficient construction, not yet a diffusion law. -/
def timeGaussianCholesky (ε : ℝ) (i : Fin 3) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  planarCholesky (C.timeGaussianCovariance ε 0 w) (C.timeGaussianCovariance ε 1 w)
    (C.timeGaussianCovariance ε 2 w) i

theorem timeGaussianCovariance_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (i : Fin 3) : Measurable (C.timeGaussianCovariance ε i) := by
  fin_cases i
  · exact (C.timeGaussianCoefficient_measurable ε _ (C.generatorCoefficientVector_measurable H 0)).add_const ε
  · exact C.timeGaussianCoefficient_measurable ε _ (C.generatorCoefficientVector_measurable H 1)
  · exact (C.timeGaussianCoefficient_measurable ε _ (C.generatorCoefficientVector_measurable H 2)).add_const ε

theorem timeGaussianCholesky_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (i : Fin 3) : Measurable (C.timeGaussianCholesky ε i) :=
  planarCholesky_measurable _ _ _ (C.timeGaussianCovariance_measurable H ε 0)
    (C.timeGaussianCovariance_measurable H ε 1) (C.timeGaussianCovariance_measurable H ε 2) i

theorem timeGaussianCholesky_factorization (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀z : ℝ×ℝ,
      (C.timeGaussianCholesky ε 0 (t,z))^2=C.timeGaussianCovariance ε 0 (t,z) ∧
      C.timeGaussianCholesky ε 0 (t,z)*C.timeGaussianCholesky ε 1 (t,z)=
        C.timeGaussianCovariance ε 1 (t,z) ∧
      (C.timeGaussianCholesky ε 1 (t,z))^2+(C.timeGaussianCholesky ε 2 (t,z))^2=
        C.timeGaussianCovariance ε 2 (t,z) := by
  filter_upwards [C.timeGaussianCovariance_elliptic H ε hε] with t ht
  intro z
  have hp:=planar_elliptic_pivots _ _ _ ε hε (ht z)
  exact planarCholesky_covariance _ _ _ (hε.trans_le hp.1) (hε.le.trans hp.2)

theorem timeGaussianCholesky_contDiff_one (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 3,
      ContDiff ℝ 1 (fun z=>C.timeGaussianCholesky ε i (t,z)) := by
  filter_upwards [C.timeGaussianCovariance_elliptic H ε hε,
    C.timeGaussianCoefficients_contDiff_one H ε hε] with t ht hc
  intro i
  apply contDiff_iff_contDiffAt.mpr
  intro z
  have hp:=planar_elliptic_pivots _ _ _ ε hε (ht z)
  exact planarCholesky_contDiffAt _ _ _ z (hc.1 0).contDiffAt (hc.1 1).contDiffAt
    (hc.1 2).contDiffAt (hε.trans_le hp.1) (hε.trans_le hp.2) i

/-- Adding the heat covariance preserves the uniform local bounds of the
averaged entries and does not alter their spatial derivatives. -/
theorem timeGaussianCovariance_uniform_local_C1_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 3,∀z∈S,
      ‖C.timeGaussianCovariance ε i (t,z)‖≤B ∧
      ‖fderiv ℝ (fun y=>C.timeGaussianCovariance ε i (t,y)) z‖≤B := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCoefficients_uniform_local_C1_budget H hlampos hi₀ ε hε S hS
  refine ⟨B+ε,by positivity,?_⟩
  filter_upwards [hb] with t ht
  intro i z hz
  fin_cases i
  · have hh:=ht 0 z hz
    change ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector 0) (t,z)+ε‖≤B+ε ∧ _
    refine ⟨(norm_add_le _ _).trans ?_,?_⟩
    · rw [Real.norm_of_nonneg hε.le]; linarith [hh.1]
    · change ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector 0) (t,y)+ε) z‖≤B+ε
      rw [fderiv_add_const]; linarith [hh.2]
  · have hh:=ht 1 z hz
    exact ⟨hh.1.trans (by linarith),hh.2.trans (by linarith)⟩
  · have hh:=ht 2 z hz
    change ‖C.timeGaussianCoefficient ε (C.generatorCoefficientVector 2) (t,z)+ε‖≤B+ε ∧ _
    refine ⟨(norm_add_le _ _).trans ?_,?_⟩
    · rw [Real.norm_of_nonneg hε.le]; linarith [hh.1]
    · change ‖fderiv ℝ (fun y=>C.timeGaussianCoefficient ε (C.generatorCoefficientVector 2) (t,y)+ε) z‖≤B+ε
      rw [fderiv_add_const]; linarith [hh.2]

/-- The actual square-root covariance has a local bound for both its
values and derivatives that is uniform in time (outside a null set).
No L2 budget or extra moment is an input. -/
theorem timeGaussianCholesky_uniform_local_C1_budget (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (S : Set (ℝ×ℝ)) (hS : IsCompact S) :
    ∃B : ℝ,0≤B ∧ ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 3,∀z∈S,
      ‖C.timeGaussianCholesky ε i (t,z)‖≤B ∧
      ‖fderiv ℝ (fun y=>C.timeGaussianCholesky ε i (t,y)) z‖≤B := by
  obtain ⟨M,hM,hm⟩:=C.timeGaussianCovariance_uniform_local_C1_budget H hlampos hi₀ ε hε S hS
  obtain ⟨B,hB,hb⟩:=planarCholesky_composition_C1_bound ε M hε hM
  refine ⟨B,hB,?_⟩
  filter_upwards [hm,C.timeGaussianCovariance_elliptic H ε hε,
    C.timeGaussianCoefficients_contDiff_one H ε hε] with t ht hell hc
  intro i z hz
  exact hb _ _ _ z ((hc.1 0).differentiable (by norm_num) z)
    ((hc.1 1).differentiable (by norm_num) z) ((hc.1 2).differentiable (by norm_num) z)
    (ht 0 z hz).1 (ht 1 z hz).1 (ht 2 z hz).1
    (ht 0 z hz).2 (ht 1 z hz).2 (ht 2 z hz).2 (hell z) i

/-- At every fixed spatial point the actual diffusion entries are square
integrable in time; their uniform local control was proved above. -/
theorem timeGaussianCholesky_memLp_two (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (z : ℝ×ℝ) (i : Fin 3) :
    MemLp (fun t=>C.timeGaussianCholesky ε i (t,z)) 2 (compactTimeMeasure d.T) := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianCholesky_uniform_local_C1_budget H hlampos hi₀ ε hε
    {z} (isCompact_singleton)
  apply (memLp_const B).mono
    ((C.timeGaussianCholesky_measurable H ε i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards [hb] with t ht
  exact (ht i z (mem_singleton z)).1.trans_eq (Real.norm_of_nonneg hB).symm

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
