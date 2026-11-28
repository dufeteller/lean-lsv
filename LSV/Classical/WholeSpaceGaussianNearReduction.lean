import LSV.Classical.WholeSpaceGaussianCutoffSource
import LSV.Classical.WholeSpaceGaussianAdjointDefects
import LSV.Classical.WholeSpaceGaussianStrongTimeEquation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Fubini turns a genuine local identity between integrable sources
into a bound for their integrated L1 discrepancy. -/
theorem integrated_source_difference_bound
    (μ : Measure ℝ) [SFinite μ] (D : Set (ℝ×ℝ)) (hD : MeasurableSet D)
    (A G F : ℝ×(ℝ×ℝ)→ℝ)
    (hA : Integrable A (μ.prod volume)) (hG : Integrable G (μ.prod volume))
    (hF : Integrable F (μ.prod volume))
    (he : ∀ᵐs∂μ,∀z∈D,G (s,z)-A (s,z)=F (s,z)) :
    (∫z in D,|(∫s,A (s,z)∂μ)-(∫s,G (s,z)∂μ)|)≤∫s,(∫z,|F (s,z)|)∂μ := by
  calc
    _≤∫z in D,(∫s,|F (s,z)|∂μ) := by
      apply integral_mono_ae (hA.integral_prod_right.sub hG.integral_prod_right).abs.integrableOn
        hF.abs.integral_prod_right.integrableOn
      filter_upwards [hA.prod_left_ae.filter_mono ae_restrict_le,
        hG.prod_left_ae.filter_mono ae_restrict_le,ae_restrict_mem hD] with z hAz hGz hz
      have hid : (∫s,G (s,z)∂μ)-(∫s,A (s,z)∂μ)=∫s,F (s,z)∂μ := by
        rw [←integral_sub hGz hAz]
        exact integral_congr_ae (he.mono (fun s hs=>hs z hz))
      change |(∫s,A (s,z)∂μ)-(∫s,G (s,z)∂μ)|≤_
      rw [abs_sub_comm,hid]
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s=>F (s,z))
    _≤∫z,(∫s,|F (s,z)|∂μ) :=
      setIntegral_le_integral hF.abs.integral_prod_right
        (ae_of_all _ (fun z=>integral_nonneg (fun s=>abs_nonneg _)))
    _=_:=(integral_integral_swap hF.abs).symm

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The spatial Euler remainder uses the actual transported cutoff
density and the actual adjoint of that same frozen density. -/
def localizedGaussianEulerSpatialResidual (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j k : ℕ) : ℝ :=
  ∫z in Metric.ball 0 (2*((n:ℝ)+1)),
    |C.localizedGaussianEulerNearDensity H ε n j k z-
      C.timeGaussianCutoffDensity ε n ((k:ℝ)*planarEulerMesh d.T j) z-
      ∫s in Ioc ((k:ℝ)*planarEulerMesh d.T j) (((k:ℝ)+1)*planarEulerMesh d.T j),
        C.timeGaussianCutoffSource ε n ((k:ℝ)*planarEulerMesh d.T j) (s,z)|

def localizedGaussianEulerSpatialResidualSum (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j : ℕ) : ℝ :=
  ∑k∈Finset.range (j+1),C.localizedGaussianEulerSpatialResidual H ε n j k

theorem localizedGaussianEulerSpatialResidual_nonnegative (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j k : ℕ) : 0≤C.localizedGaussianEulerSpatialResidual H ε n j k :=
  integral_nonneg (fun _=>abs_nonneg _)

theorem localizedGaussianEulerNearDensity_integrable (H : WholeSpaceGeneratorFluxes C)
    (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n j k : ℕ) :
    Integrable (C.localizedGaussianEulerNearDensity H ε n j k) volume := by
  let q:=C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T j)
  let qnear:=(q : Measure (ℝ×ℝ)).withDensity (fun z=>ENNReal.ofReal (spatialAdjointBufferCutoff n z))
  have hnear : qnear≤(q : Measure (ℝ×ℝ)) := by
    calc
      _≤(q : Measure (ℝ×ℝ)).withDensity (fun _=>1):=
        withDensity_mono (ae_of_all _ (fun z=>by
          simpa using ENNReal.ofReal_le_ofReal (spatialAdjointBufferCutoff_bounds n z).2))
      _=_:=withDensity_one
  letI : IsFiniteMeasure qnear:=isFiniteMeasure_of_le (q : Measure (ℝ×ℝ)) hnear
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
  exact ((C.localizedGaussianField H ε (4*n+3)).eulerAdjointDensity_spec
    ((k:ℝ)*planarEulerMesh d.T j) (planarEulerMesh d.T j) ε K
    (planarEulerMesh_pos d.T hT j) hε
    (ae_restrict_of_ae (hb.mono (fun s hs i=>(hs.2 i).1)))
    (ae_restrict_of_ae (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3))) qnear).2.2.1

/-- Each actual near-field error splits into a spatial Euler remainder
and the already constructed temporal freezing error. All integrability
and primitive identities are derived from the same original curve. -/
theorem localizedGaussianEuler_near_error_le_spatial_freeze
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n j k : ℕ) (hk : k≤j) :
    C.localizedGaussianEulerNearError H ε n j k≤
      C.localizedGaussianEulerSpatialResidual H ε n j k+
        ∫s in Ioc ((k:ℝ)*planarEulerMesh d.T j) (((k:ℝ)+1)*planarEulerMesh d.T j),
          ∫z,|C.timeGaussianJetFreeze ε
            (C.timeGaussianRestrictedAdjoint ε (Metric.closedBall 0 (2*((n:ℝ)+1))))
            ((k:ℝ)*planarEulerMesh d.T j) (s,z)| := by
  let l:=(k:ℝ)*planarEulerMesh d.T j
  let u:=((k:ℝ)+1)*planarEulerMesh d.T j
  have hlu : l≤u:=by dsimp [l,u];nlinarith [planarEulerMesh_pos d.T hT j]
  have hl:=eulerCell_subset_time d.T hT j k hk ⟨le_rfl,hlu⟩
  have hu:=eulerCell_subset_time d.T hT j k hk ⟨hlu,le_rfl⟩
  have hm : volume.restrict (Ioc l u)≤compactTimeMeasure d.T :=
    Measure.restrict_mono (Ioc_subset_Icc_self.trans (eulerCell_subset_time d.T hT j k hk)) le_rfl
  have hAi:=(C.timeGaussianCutoffSource_integrable H hlampos hi₀ ε hε n l hl.1).mono_measure
    (Measure.prod_mono hm le_rfl)
  have hGi:=(C.timeGaussianStrongSource_integrable H ε hε).mono_measure
    (Measure.prod_mono hm le_rfl)
  let S:=Metric.closedBall (0 : ℝ×ℝ) (2*((n:ℝ)+1))
  obtain ⟨B,hB,hb⟩:=C.timeGaussianAdjointJetCoefficients_uniform_local_bound H hlampos hi₀
    ε hε S (isCompact_closedBall _ _)
  have hbc : ∀ᵐs∂compactTimeMeasure d.T,∀i : Fin 6,∀z,
      |C.timeGaussianRestrictedAdjoint ε S i (s,z)|≤B := by
    filter_upwards [hb] with s hs
    intro i z
    by_cases hz:z∈S
    · simpa only [timeGaussianRestrictedAdjoint,indicator_of_mem hz] using hs i z hz
    · simpa only [timeGaussianRestrictedAdjoint,indicator_of_notMem hz,abs_zero] using hB
  have hFi:=C.timeGaussianJetFreeze_cell_integrable ε hε (C.timeGaussianRestrictedAdjoint ε S)
    (C.timeGaussianRestrictedAdjoint_measurable H ε S Metric.isClosed_closedBall.measurableSet)
    (fun _=>B) (integrable_const B) hbc j k hk
  have hsplit:=density_L1_error_split_primitive volume (Metric.ball 0 (2*((n:ℝ)+1)))
    (C.localizedGaussianEulerNearDensity H ε n j k)
    (fun z=>C.timeGaussianDensity ε (u,z)) (C.timeGaussianCutoffDensity ε n l)
    (fun z=>∫s in Ioc l u,C.timeGaussianCutoffSource ε n l (s,z))
    (fun z=>∫s in Ioc l u,C.timeGaussianStrongSource ε (s,z))
    (C.localizedGaussianEulerNearDensity_integrable H hlampos hi₀ ε hε n j k).integrableOn
    (C.timeGaussianDensity_integrable_mass ε hε u hu.1).1.integrableOn
    (C.timeGaussianCutoffDensity_jet_integrable ε hε n l hl.1 0).integrableOn
    hAi.integral_prod_right.integrableOn hGi.integral_prod_right.integrableOn (by
      filter_upwards [(C.timeGaussianDensity_strong_increment H ε hε l u hl hlu hu.2).1.filter_mono
        ae_restrict_le,ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz hzD
      have hzn : ‖z‖≤2*((n:ℝ)+1) := by
        exact (show ‖z‖<2*((n:ℝ)+1) by simpa only [Metric.mem_ball,dist_zero_right] using hzD).le
      rw [(C.timeGaussianCutoffDensity_eventuallyEq ε n l z hzn).eq_of_nhds]
      simpa only [intervalIntegral.integral_of_le hlu] using hz)
  have hfreeze:=integrated_source_difference_bound (volume.restrict (Ioc l u))
    (Metric.ball 0 (2*((n:ℝ)+1))) Metric.isOpen_ball.measurableSet
    (C.timeGaussianCutoffSource ε n l) (C.timeGaussianStrongSource ε)
    (C.timeGaussianJetFreeze ε (C.timeGaussianRestrictedAdjoint ε S) l) hAi hGi hFi (by
      filter_upwards [(C.timeGaussianCutoffSource_freeze_identity H ε hε n l hl.1).filter_mono
        (ae_mono hm)] with s hs
      intro z hz
      exact hs z (show ‖z‖≤2*((n:ℝ)+1) from
        (show ‖z‖<2*((n:ℝ)+1) by simpa only [Metric.mem_ball,dist_zero_right] using hz).le))
  have hh:=hsplit.trans (add_le_add le_rfl hfreeze)
  simpa only [localizedGaussianEulerNearError,localizedGaussianEulerSpatialResidual,
    l,u,S,Nat.cast_add,Nat.cast_one] using hh

theorem localizedGaussianEuler_near_error_sum_le_spatial_freeze
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n j : ℕ) :
    C.localizedGaussianEulerNearErrorSum H ε n j≤
      C.localizedGaussianEulerSpatialResidualSum H ε n j+
        C.timeGaussianJetFreezeError ε
          (C.timeGaussianRestrictedAdjoint ε (Metric.closedBall 0 (2*((n:ℝ)+1)))) j := by
  simpa only [localizedGaussianEulerNearErrorSum,localizedGaussianEulerSpatialResidualSum,
    timeGaussianJetFreezeError,Finset.sum_add_distrib] using
    Finset.sum_le_sum (s:=Finset.range (j+1)) (fun k hk=>
      C.localizedGaussianEuler_near_error_le_spatial_freeze H hlampos hi₀ ε hε n j k
        (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))

/-- The only remaining premise is convergence of the actual spatial
Euler remainder sum. The temporal part is proved to vanish here. -/
theorem localizedGaussianEuler_near_error_tendsto_of_spatial_residual
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (hsp : Tendsto (C.localizedGaussianEulerSpatialResidualSum H ε n) atTop (𝓝 0)) :
    Tendsto (C.localizedGaussianEulerNearErrorSum H ε n) atTop (𝓝 0) := by
  have hf:=C.timeGaussianRestrictedAdjoint_freeze_tendsto H hlampos hi₀ ε hε
    (Metric.closedBall 0 (2*((n:ℝ)+1))) (isCompact_closedBall _ _)
  have hu:=hsp.add hf
  simp only [zero_add] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun j=>Finset.sum_nonneg (fun k _=>C.localizedGaussianEulerNearError_nonnegative H ε n j k))
    (C.localizedGaussianEuler_near_error_sum_le_spatial_freeze H hlampos hi₀ ε hε n)

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
