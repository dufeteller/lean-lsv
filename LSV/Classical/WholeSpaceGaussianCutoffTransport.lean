import LSV.Classical.WholeSpaceGaussianNearReduction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The near-field source measure is exactly the cutoff density already
proved C3 and compactly supported. No new density representation is assumed. -/
theorem timeGaussianLaw_cutoff_density (ε : ℝ) (hε : 0<ε)
    (n : ℕ) (r : ℝ) (hr : 0≤r) :
    (C.timeGaussianLaw ε r : Measure (ℝ×ℝ)).withDensity
      (fun z=>ENNReal.ofReal (spatialAdjointBufferCutoff n z))=
      volume.withDensity (fun z=>ENNReal.ofReal (C.timeGaussianCutoffDensity ε n r z)) := by
  have hm : Measurable (fun z=>ENNReal.ofReal (C.timeGaussianDensity ε (r,z))) :=
    ((C.timeGaussianDensity_measurable ε).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  rw [C.timeGaussianLaw_density ε hε r hr,
    ←withDensity_mul volume hm
      (spatialAdjointBufferCutoff_smooth n).continuous.measurable.ennreal_ofReal]
  congr 1
  funext z
  simp only [Pi.mul_apply,timeGaussianCutoffDensity]
  rw [ENNReal.ofReal_mul (spatialAdjointBufferCutoff_bounds n z).1,mul_comm]

/-- The actual transported near density has the real source-integral
formula to which a spatial Taylor estimate can be applied. -/
theorem localizedGaussianEulerNearDensity_eq_source_integral
    (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) (hε : 0<ε) (n j k : ℕ) (y : ℝ×ℝ) :
    C.localizedGaussianEulerNearDensity H ε n j k y=
      ∫x,C.timeGaussianCutoffDensity ε n ((k:ℝ)*planarEulerMesh d.T j) x*
        ((C.localizedGaussianField H ε (4*n+3)).eulerStep
          ((k:ℝ)*planarEulerMesh d.T j) (planarEulerMesh d.T j)).density x y := by
  have hr : 0≤(k:ℝ)*planarEulerMesh d.T j :=
    mul_nonneg (Nat.cast_nonneg _) (planarEulerMesh_pos d.T hT j).le
  unfold localizedGaussianEulerNearDensity PlanarCoefficientField.eulerAdjointDensity
  rw [C.timeGaussianLaw_cutoff_density ε hε n _ hr,
    integral_withDensity_eq_integral_toReal_smul
      (C.timeGaussianCutoffDensity_contDiff_two ε hε n _ hr).continuous.measurable.ennreal_ofReal
      (ae_of_all _ (fun z=>ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    dsimp only
    rw [ENNReal.toReal_ofReal (C.timeGaussianCutoffDensity_nonnegative ε hε n _ hr x)]
    rfl)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
