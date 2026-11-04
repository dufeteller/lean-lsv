import LSV.SpatialGaussianLawJets
import LSV.Classical.WholeSpaceGaussianFluxL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Borel representatives of the genuine spatial derivatives of each
Gaussian coefficient-law flux. -/
def timeGaussianFluxJet (ε : ℝ) (i : Fin 4) (j : Fin 6) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialWeightedConvolution (C.law w.1 : Measure (ℝ×ℝ))
    (spatialGaussianJet (ε*(1+w.1)) j) (fun y=>C.generatorCoefficientVector i (w.1,y)) w.2

def timeGaussianDensityJet (ε : ℝ) (j : Fin 6) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  spatialWeightedConvolution (C.law w.1 : Measure (ℝ×ℝ))
    (spatialGaussianJet (ε*(1+w.1)) j) (fun _=>1) w.2

theorem timeGaussianFluxJet_measurable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (i : Fin 4) (j : Fin 6) : Measurable (C.timeGaussianFluxJet ε i j) :=
  spatialWeightedConvolution_variable_measurable C.law C.continuous _
    ((spatialGaussianJet_measurable j).comp ((by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ)=>ε*(1+w.1))).prodMk measurable_snd))
    _ (C.generatorCoefficientVector_measurable H i)

theorem timeGaussianDensityJet_measurable (ε : ℝ) (j : Fin 6) :
    Measurable (C.timeGaussianDensityJet ε j) :=
  spatialWeightedConvolution_variable_measurable C.law C.continuous _
    ((spatialGaussianJet_measurable j).comp ((by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ)=>ε*(1+w.1))).prodMk measurable_snd))
    _ measurable_const

theorem timeGaussianFluxJet_actual (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∀ᵐt∂compactTimeMeasure d.T,∀i : Fin 4,∀j : Fin 6,
      spatialTestJet (fun z=>C.timeGaussianFluxVector ε i (t,z)) j=
        fun z=>C.timeGaussianFluxJet ε i j (t,z) := by
  filter_upwards [C.generatorCoefficientVector_integrable_slices H,ae_restrict_mem measurableSet_Icc]
    with t ht hs
  intro i j
  exact spatialGaussianLawWeight_jet (C.law t) (ε*(1+t)) (mul_pos hε (by linarith [hs.1]))
    _ ((C.generatorCoefficientVector_measurable H i).comp (measurable_const.prodMk measurable_id)) (ht i) j

theorem timeGaussianDensityJet_actual (ε : ℝ) (hε : 0<ε) (t : ℝ) (ht : 0≤t) (j : Fin 6) :
    spatialTestJet (fun z=>C.timeGaussianDensity ε (t,z)) j=
      fun z=>C.timeGaussianDensityJet ε j (t,z) :=
  spatialGaussianLawWeight_jet (C.law t) (ε*(1+t)) (mul_pos hε (by linarith))
    (fun _=>1) measurable_const (integrable_const 1) j

/-- All four actual fluxes and all their spatial derivatives through
order2 are space-time L1, with only the original occupation budgets.
The common constant is constructed from ε and is independent of time. -/
theorem timeGaussianFluxJet_uniform_occupation_L1 (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    ∃B : ℝ,0≤B ∧ ∀i : Fin 4,∀j : Fin 6,
      Integrable (C.timeGaussianFluxJet ε i j) ((compactTimeMeasure d.T).prod volume) ∧
        (∫w,‖C.timeGaussianFluxJet ε i j w‖ ∂(compactTimeMeasure d.T).prod volume)≤
          B*(∫w,‖C.generatorCoefficientVector i w‖
            ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous)) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianJet_uniform_L1_bound ε hε
  refine ⟨B,hB,?_⟩
  intro i j
  apply spatialWeightedConvolution_integrable_occupation_norm_le
    (compactTimeMeasure d.T) C.law C.continuous _
    ((spatialGaussianJet_measurable j).comp ((by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ)=>ε*(1+w.1))).prodMk measurable_snd))
    B hB _ _ (C.generatorCoefficientVector_measurable H i)
    (C.generatorCoefficientVector_integrable_occupation H i)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hb (ε*(1+t)) (by nlinarith [ht.1]) j

theorem timeGaussianDensityJet_integrable (ε : ℝ) (hε : 0<ε) (j : Fin 6) :
    Integrable (C.timeGaussianDensityJet ε j) ((compactTimeMeasure d.T).prod volume) := by
  obtain ⟨B,hB,hb⟩:=spatialGaussianJet_uniform_L1_bound ε hε
  exact (spatialWeightedConvolution_integrable_occupation_norm_le
    (compactTimeMeasure d.T) C.law C.continuous _
    ((spatialGaussianJet_measurable j).comp ((by fun_prop : Measurable (fun w : ℝ×(ℝ×ℝ)=>ε*(1+w.1))).prodMk measurable_snd))
    B hB (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hb (ε*(1+t)) (by nlinarith [ht.1]) j)
    (fun _=>1) measurable_const (integrable_const 1)).1

/-- The real adjoint source; signs agree with the original price drift
−aw/2, with no added drift from the Gaussian heat regularization. -/
def timeGaussianStrongSource (ε : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ε/2*(C.timeGaussianDensityJet ε 3 w+C.timeGaussianDensityJet ε 5 w)+
    (C.timeGaussianFluxJet ε 0 3 w+C.timeGaussianFluxJet ε 0 1 w)/2+
    C.timeGaussianFluxJet ε 1 4 w+C.timeGaussianFluxJet ε 2 5 w/2-
    C.timeGaussianFluxJet ε 3 2 w

theorem timeGaussianStrongSource_measurable (H : WholeSpaceGeneratorFluxes C) (ε : ℝ) :
    Measurable (C.timeGaussianStrongSource ε) := by
  exact (((((C.timeGaussianDensityJet_measurable ε 3).add
    (C.timeGaussianDensityJet_measurable ε 5)).const_mul (ε/2)).add
      (((C.timeGaussianFluxJet_measurable H ε 0 3).add
        (C.timeGaussianFluxJet_measurable H ε 0 1)).div_const 2)).add
      (C.timeGaussianFluxJet_measurable H ε 1 4)).add
      ((C.timeGaussianFluxJet_measurable H ε 2 5).div_const 2) |>.sub
      (C.timeGaussianFluxJet_measurable H ε 3 2)

theorem timeGaussianStrongSource_integrable (H : WholeSpaceGeneratorFluxes C)
    (ε : ℝ) (hε : 0<ε) :
    Integrable (C.timeGaussianStrongSource ε) ((compactTimeMeasure d.T).prod volume) := by
  obtain ⟨B,hB,hb⟩:=C.timeGaussianFluxJet_uniform_occupation_L1 H ε hε
  exact (((((C.timeGaussianDensityJet_integrable ε hε 3).add
    (C.timeGaussianDensityJet_integrable ε hε 5)).const_mul (ε/2)).add
      (((hb 0 3).1.add (hb 0 1).1).div_const 2)).add (hb 1 4).1).add
      ((hb 2 5).1.div_const 2) |>.sub (hb 3 2).1

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
