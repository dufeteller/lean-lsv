import LSV.PlanarCellAdjoint
import LSV.PlanarEulerAdjointDriftCorrection
import LSV.Classical.WholeSpaceGaussianAveragedC3
import LSV.Classical.WholeSpaceGaussianCutoffC3Uniform

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The order-h adjoint of the actual averaged field is the integral of
the original Borel source with the same frozen cutoff density. -/
theorem localizedGaussianEuler_cell_adjoint_eq
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (ht : t∈Icc 0 d.T)
    (hh : 0<h) (hu : t+h≤d.T) (x : ℝ × ℝ) :
    let F := C.localizedGaussianField H ε (4*n+3)
    (∫s in Ioc t (t+h), C.timeGaussianCutoffSource ε n t (s,x)) =
      h*spatialAdjointDensity (F.eulerAveragedDrift t h) (F.eulerAveragedCovariance t h)
        (C.timeGaussianCutoffDensity ε n t) x := by
  let F := C.localizedGaussianField H ε (4*n+3)
  obtain ⟨K,_,hK⟩ := C.localizedGaussianField_uniform_global_C3_budget H hlampos hi₀ ε hε (4*n+3)
  obtain ⟨B,_,hB⟩ := C.timeGaussianCutoffDensity_uniform_jet_C1 ε hε n
  have hμ : (volume : Measure ℝ).restrict (Ioc t (t+h)) ≤ compactTimeMeasure d.T :=
    Measure.restrict_mono
      (show Ioc t (t+h) ⊆ Icc 0 d.T from fun _ hs => ⟨ht.1.trans hs.1.le,hs.2.trans hu⟩) le_rfl
  calc
    _ = ∫s in Ioc t (t+h), spatialAdjointDensity
        (fun i y => F.drift i (s,y)) (fun i y => F.covariance i (s,y))
        (C.timeGaussianCutoffDensity ε n t) x := by
      apply integral_congr_ae
      exact ((C.timeGaussianCutoffSource_eq_localized_adjoint H ε hε n t ht.1).filter_mono
        (ae_mono hμ)).mono (fun s hs => hs x)
    _ = _ := F.cell_integral_adjoint_eq _ (C.timeGaussianCutoffDensity_contDiff_three ε hε n t ht.1)
      K B hK (hB t ht) t h hh x

/-- The raw second moment correction is spatially integrable on the
observed ball with an L1 bound chosen before the time cell. -/
theorem localizedGaussianEuler_drift_square_adjoint_uniform_L1
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃M : ℝ, 0≤M ∧ ∀t∈Icc 0 d.T, ∀h : ℝ, 0<h →
      let F := C.localizedGaussianField H ε (4*n+3)
      let A := spatialAdjointDensity (fun _ _ => 0)
        (planarDriftSquareCovariance (F.eulerAveragedDrift t h)) (C.timeGaussianCutoffDensity ε n t)
      Integrable A volume ∧ (∫x in Metric.ball 0 (2*((n:ℝ)+1)), |A x|) ≤ M := by
  obtain ⟨K,hK,hb⟩ := C.localizedGaussianEuler_averaged_uniform_C3 H hlampos hi₀ ε hε (4*n+3)
  obtain ⟨B,hB,hp⟩ := C.timeGaussianCutoffDensity_uniform_jet_C1 ε hε n
  let S := Metric.ball (0 : ℝ × ℝ) (2*((n:ℝ)+1))
  let μ := (volume : Measure (ℝ × ℝ)).restrict S
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top.ne)
  refine ⟨128*K*K*B*μ.real univ,by positivity,?_⟩
  intro t ht h hh
  let b := (C.localizedGaussianField H ε (4*n+3)).eulerAveragedDrift t h
  let p := C.timeGaussianCutoffDensity ε n t
  let A := spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance b) p
  have hc (i : Fin 2) : ContDiff ℝ 3 (b i) := ((hb t h hh).1 i).1
  have hpc := C.timeGaussianCutoffDensity_contDiff_three ε hε n t ht.1
  have hi : Integrable A volume := spatialAdjointDensity_c2_integrable _ _ _
    (fun _ => contDiff_const)
    (fun i => (planarDriftSquareCovariance_contDiff b hc i).of_le (by norm_num))
    (hpc.of_le (by norm_num)) (C.timeGaussianCutoffDensity_compact ε n t)
  refine ⟨hi,?_⟩
  change (∫x, |A x| ∂μ) ≤ _
  calc
    _ ≤ ∫_ : ℝ × ℝ, 128*K*K*B ∂μ := integral_mono hi.abs.integrableOn (integrable_const _)
      (planarDriftSquareAdjoint_bound b p K B hc hpc (fun i => ((hb t h hh).1 i).2) (hp t ht))
    _ = _ := by rw [integral_const,smul_eq_mul,mul_comm]

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
