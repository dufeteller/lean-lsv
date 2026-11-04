import LSV.PlanarEulerAdjointDefect
import LSV.SpatialAdjointBufferCutoff
import LSV.Classical.WholeSpaceGaussianKilledComparison

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Actual transported near-field density: field localization 4n+3,
source cutoff with radii 3(n+1),4(n+1), and the original smoothed law. -/
def localizedGaussianEulerNearDensity (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j k : ℕ) (y : ℝ×ℝ) : ℝ :=
  (C.localizedGaussianField H ε (4*n+3)).eulerAdjointDensity
    ((k:ℝ)*planarEulerMesh d.T j) (planarEulerMesh d.T j)
    ((C.timeGaussianLaw ε ((k:ℝ)*planarEulerMesh d.T j) : Measure (ℝ×ℝ)).withDensity
      (fun x=>ENNReal.ofReal (spatialAdjointBufferCutoff n x))) y

def localizedGaussianEulerNearError (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j k : ℕ) : ℝ :=
  ∫y in Metric.ball 0 (2*((n:ℝ)+1)),
    |C.localizedGaussianEulerNearDensity H ε n j k y-
      C.timeGaussianDensity ε (((k+1:ℕ):ℝ)*planarEulerMesh d.T j,y)|

def localizedGaussianEulerNearErrorSum (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j : ℕ) : ℝ :=
  ∑k∈Finset.range (j+1),C.localizedGaussianEulerNearError H ε n j k

theorem localizedGaussianEulerNearError_nonnegative (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (n j k : ℕ) : 0≤C.localizedGaussianEulerNearError H ε n j k :=
  integral_nonneg (fun y=>abs_nonneg _)

/-- The actual full positive-defect sum is bounded by the sum of actual
near-field L1 errors and an explicitly vanishing buffer-entry term. All
coefficient bounds are derived from the same original G0 data. -/
theorem localizedGaussianEuler_defect_sum_le_near_error
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) :
    ∃K : ℝ,0≤K ∧ ∀j,
      C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1)) j≤
        ENNReal.ofReal (C.localizedGaussianEulerNearErrorSum H ε n j)+
          ENNReal.ofReal (24*Real.exp (K*(Real.sqrt d.T+1/2))*d.T*
            Real.sqrt (planarEulerMesh d.T j)/((n:ℝ)+1)^3) := by
  obtain ⟨K,hK,L,hb⟩:=C.localizedGaussianField_uniform_global_budget H hlampos hi₀ ε hε (4*n+3)
  refine ⟨K,hK,?_⟩
  intro j
  let h:=planarEulerMesh d.T j
  have hh : 0<h:=planarEulerMesh_pos d.T hT j
  have hhT : h≤d.T:=by
    dsimp [h,planarEulerMesh]
    exact div_le_self hT.le (by norm_cast; omega)
  let B:=24*Real.exp (K*(Real.sqrt d.T+1/2))
  have hB : 0≤B:=by dsimp [B]; positivity
  have hstep (k : ℕ) :
      destinationKernelPositiveDefect
        (fun k=>((C.localizedGaussianField H ε (4*n+3)).eulerStep ((k:ℝ)*h) h).kernel)
        (fun k=>(C.timeGaussianLaw ε ((k:ℝ)*h) : Measure (ℝ×ℝ)))
        (fun _=>Metric.ball 0 (2*((n:ℝ)+1))) k univ≤
      ENNReal.ofReal (C.localizedGaussianEulerNearError H ε n j k)+
        ENNReal.ofReal (B*h*Real.sqrt h/((n:ℝ)+1)^3) := by
    have ht' : 0≤((k+1:ℕ):ℝ)*h:=mul_nonneg (Nat.cast_nonneg _) hh.le
    have hc := (C.localizedGaussianField H ε (4*n+3)).eulerStep_cutoff_defect_le_adjoint_error
      ε K d.T ((k:ℝ)*h) h hε hK hh hhT
      (ae_restrict_of_ae (hb.mono (fun t ht i=>(ht.1 i).1)))
      (ae_restrict_of_ae (hb.mono (fun t ht i=>(ht.2 i).1)))
      (ae_restrict_of_ae (C.localizedGaussianCovariance_elliptic H ε hε (4*n+3)))
      (C.timeGaussianLaw ε ((k:ℝ)*h)) (C.timeGaussianLaw ε (((k+1:ℕ):ℝ)*h))
      (spatialAdjointBufferCutoff n) (spatialAdjointBufferCutoff_smooth n).continuous.measurable
      (spatialAdjointBufferCutoff_bounds n) (2*((n:ℝ)+1)) ((n:ℝ)+1) (by positivity)
      (fun x hx=>spatialAdjointBufferCutoff_one n x (by linarith))
      (fun y=>C.timeGaussianDensity ε (((k+1:ℕ):ℝ)*h,y))
      ((C.timeGaussianDensity_measurable ε).comp (measurable_const.prodMk measurable_id))
      (ae_of_all _ (fun y=>(C.timeGaussianDensity_positive ε hε _ ht').le))
      (C.timeGaussianDensity_integrable_mass ε hε _ ht').1
      (C.timeGaussianLaw_density ε hε _ ht')
    exact hc
  calc
    _≤∑k∈Finset.range (j+1),
        (ENNReal.ofReal (C.localizedGaussianEulerNearError H ε n j k)+
          ENNReal.ofReal (B*h*Real.sqrt h/((n:ℝ)+1)^3)) :=
      Finset.sum_le_sum (fun k hk=>hstep k)
    _=(∑k∈Finset.range (j+1),ENNReal.ofReal (C.localizedGaussianEulerNearError H ε n j k))+
        ∑k∈Finset.range (j+1),ENNReal.ofReal (B*h*Real.sqrt h/((n:ℝ)+1)^3) :=
      Finset.sum_add_distrib
    _=ENNReal.ofReal (C.localizedGaussianEulerNearErrorSum H ε n j)+
        ENNReal.ofReal (((j+1:ℕ):ℝ)*(B*h*Real.sqrt h/((n:ℝ)+1)^3)) := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun k hk=>C.localizedGaussianEulerNearError_nonnegative H ε n j k),
        ←ENNReal.ofReal_sum_of_nonneg (fun k hk=>by positivity)]
      simp [localizedGaussianEulerNearErrorSum]
    _=_:=by
      congr 2
      have hcover : ((j+1:ℕ):ℝ)*h=d.T:=planarEulerMesh_covers d.T j
      calc
        _=(((j+1:ℕ):ℝ)*h)*(B*Real.sqrt h/((n:ℝ)+1)^3):=by ring
        _=d.T*(B*Real.sqrt h/((n:ℝ)+1)^3):=by rw [hcover]
        _=_:=by dsimp [B,h]; ring

/-- For the actual family, vanishing of the single near-field L1 error
sum implies vanishing of the full positive-defect sum. The near-field
convergence remains an explicit analytic premise. -/
theorem localizedGaussianEuler_defects_tendsto_of_near_error
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (hne : Tendsto (C.localizedGaussianEulerNearErrorSum H ε n) atTop (𝓝 0)) :
    Tendsto (C.localizedGaussianEulerDestinationDefectSum H ε (4*n+3) (2*((n:ℝ)+1)))
      atTop (𝓝 0) := by
  obtain ⟨K,hK,hb⟩:=C.localizedGaussianEuler_defect_sum_le_near_error H hlampos hi₀ ε hε n
  have he : Tendsto (fun j=>ENNReal.ofReal (C.localizedGaussianEulerNearErrorSum H ε n j))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hne
  have hs : Tendsto (fun j=>Real.sqrt (planarEulerMesh d.T j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp
      (planarEulerMesh_tendsto_zero d.T)
  have hr : Tendsto (fun j=>24*Real.exp (K*(Real.sqrt d.T+1/2))*d.T*
      Real.sqrt (planarEulerMesh d.T j)/((n:ℝ)+1)^3) atTop (𝓝 0) := by
    simpa using (hs.const_mul (24*Real.exp (K*(Real.sqrt d.T+1/2))*d.T)).div_const (((n:ℝ)+1)^3)
  have hr' : Tendsto (fun j=>ENNReal.ofReal (24*Real.exp (K*(Real.sqrt d.T+1/2))*d.T*
      Real.sqrt (planarEulerMesh d.T j)/((n:ℝ)+1)^3)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  have he' := he.add hr'
  simp only [zero_add] at he'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he' (fun _=>bot_le) hb


/-- The entire support of the near-field source lies in the true plateau
of the unchanged Gaussian coefficients. -/
theorem localizedGaussianField_eq_on_adjoint_buffer
    (ε : ℝ) (n : ℕ) (t : ℝ) (ht : t∈Icc 0 d.T) (z : ℝ×ℝ)
    (hz : z∈tsupport (spatialAdjointBufferCutoff n)) :
    (∀i : Fin 3,C.localizedGaussianCovariance ε (4*n+3) i (t,z)=C.timeGaussianCovariance ε i (t,z)) ∧
    (∀i : Fin 2,C.localizedGaussianDrift ε (4*n+3) i (t,z)=C.timeGaussianDrift ε i (t,z)) := by
  apply C.localizedGaussianField_eq_on_closedBall ε (4*n+3) t ht z
  have hr : ((4*n+3:ℕ):ℝ)+1=4*((n:ℝ)+1):=by push_cast; ring
  rw [hr]
  exact spatialAdjointBufferCutoff_tsupport n hz

/-- Full connection to the actual continuous path law. The only
unclosed analytic input is convergence of the concrete near-field L1
error sum, not any killed-law domination or abstract discrepancy. -/
theorem localizedGaussianEuler_killed_comparison_of_near_error
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ)
    (σ : ℕ→ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hP : Tendsto (fun j=>C.localizedGaussianEulerContinuousLaw H ε (4*n+3) (σ j))
      atTop (𝓝 P))
    (hne : Tendsto (C.localizedGaussianEulerNearErrorSum H ε n) atTop (𝓝 0)) :
    ∀t : Icc (0:ℝ) d.T,
      planarKilledLaw d.T P (2*((n:ℝ)+1)) t≤(C.timeGaussianLaw ε t : Measure (ℝ×ℝ)) := by
  apply C.localizedGaussianEuler_killed_comparison_of_defects H ε (4*n+3) (2*((n:ℝ)+1)) σ hσ P hP
  exact (C.localizedGaussianEuler_defects_tendsto_of_near_error H hlampos hi₀ ε hε n hne).comp
    hσ.tendsto_atTop

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
