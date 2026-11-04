import LSV.Classical.WholeSpaceGaussianEuler
import LSV.PlanarEulerKernelDensity
import LSV.PlanarEulerGridTimes

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The explicit triangular density belongs to the actual localized
Euler step of the Gaussian regularization. All covariance integrability
and nondegeneracy are derived from the original G0 data. -/
theorem localizedGaussianEulerStep_density
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m : ℕ) (t h : ℝ) (hh : 0<h) (z : ℝ×ℝ) :
    let step := (C.localizedGaussianField H ε m).eulerStep t h
    step.kernel z=volume.withDensity (fun y=>ENNReal.ofReal (step.density z y)) ∧
      (∀y,0<step.density z y) ∧
      Integrable (step.density z) volume ∧ (∫y,step.density z y)=1 := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε m
  have hbc:=ae_restrict_of_ae (s:=Ioc t (t+h)) (hb.mono (fun s hs i=>(hs.2 i).1))
  have he:=ae_restrict_of_ae (s:=Ioc t (t+h)) (C.localizedGaussianCovariance_elliptic H ε hε m)
  have hi (i : Fin 3) := planarCellIntegral_slice_integrable _
    ((C.localizedGaussianField H ε m).covariance_measurable i) t h K
    (hbc.mono (fun s hs=>hs i)) z
  have hp:=(C.localizedGaussianField H ε m).eulerStep_diagonal_positive t h ε hh hε z hi
    (he.mono (fun s hs=>hs z))
  have hd:=(C.localizedGaussianField H ε m).eulerStep_kernel_density_of_bound t h ε K hh hε hbc he z
  exact ⟨hd.1,hd.2,((C.localizedGaussianField H ε m).eulerStep t h).density_integrable_mass z
    hp.1.ne' hp.2.ne'⟩

/-- The preceding identification applies at every cell of every genuine
Euler grid, including the first cell. No density of the initial price law
is required. -/
theorem localizedGaussianEulerGrid_kernel_density
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (m n k : ℕ) (z : ℝ×ℝ) :
    let step := (C.localizedGaussianField H ε m).eulerStep
      ((k:ℝ)*planarEulerMesh d.T n) (planarEulerMesh d.T n)
    step.kernel z=volume.withDensity (fun y=>ENNReal.ofReal (step.density z y)) ∧
      (∀y,0<step.density z y) ∧
      Integrable (step.density z) volume ∧ (∫y,step.density z y)=1 :=
  C.localizedGaussianEulerStep_density H hlampos hi₀ ε hε m _ _ (planarEulerMesh_pos d.T hT n) z

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
