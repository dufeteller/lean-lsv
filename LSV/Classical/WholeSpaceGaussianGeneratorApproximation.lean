import LSV.Classical.WholeSpaceGaussianContinuousCoefficientLimit
import LSV.Classical.WholeSpaceGaussianKilledGeneratorEquality
import LSV.Classical.OriginalPathCoefficientField
import LSV.FiniteWeightedL1Error

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- Bounded continuous space-time multipliers for the four physical fluxes. -/
def generatorJetBoundedContinuous (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ) (i:Fin 4) : (ℝ×(ℝ×ℝ))→ᵇℝ := by
  let hb := (spatialGeneratorJet_smooth φ hφ i).continuous.bounded_above_of_compact_support
    (spatialGeneratorJet_compact φ hc i)
  let B := Classical.choose hb
  have hB := Classical.choose_spec hb
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun w=>spatialGeneratorJet φ i w.2)
    ((spatialGeneratorJet_smooth φ hφ i).continuous.comp continuous_snd) B (fun w=>hB w.2)

@[simp] theorem generatorJetBoundedContinuous_apply (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ) (i:Fin 4) (w:ℝ×(ℝ×ℝ)) :
    generatorJetBoundedContinuous φ hφ hc i w=spatialGeneratorJet φ i w.2 := rfl

/-- The extra heat covariance contributes this bounded multiplier, with no drift correction. -/
def generatorHeatBoundedContinuous (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ) : (ℝ×(ℝ×ℝ))→ᵇℝ := by
  let f := fun z:ℝ×ℝ=>(partialX (partialX φ) z+partialY (partialY φ) z)/2
  have hs : Continuous f := ((smooth_partialX _ (smooth_partialX _ hφ)).continuous.add
    (smooth_partialY _ (smooth_partialY _ hφ)).continuous).div_const 2
  have hk : HasCompactSupport f := by
    apply ((spatialTestJet_compact φ hc 3).add (spatialTestJet_compact φ hc 5)).mono
    intro z hz he
    change partialX (partialX φ) z+partialY (partialY φ) z=0 at he
    exact hz (by change (_+_)/2=0; rw [he,zero_div])
  let hb := hs.bounded_above_of_compact_support hk
  let B := Classical.choose hb
  have hB := Classical.choose_spec hb
  exact BoundedContinuousFunction.ofNormedAddCommGroup (fun w=>f w.2)
    (hs.comp continuous_snd) B (fun w=>hB w.2)

@[simp] theorem generatorHeatBoundedContinuous_apply (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ) (w:ℝ×(ℝ×ℝ)) :
    generatorHeatBoundedContinuous φ hφ hc w=
      (partialX (partialX φ) w.2+partialY (partialY φ) w.2)/2 := rfl

namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d:OriginalLSVCoefficientValues} {hT:0<d.T} {lam:ℝ} {hlam:0≤lam}
    {μ₀:ProbabilityMeasure (ℝ×ℝ)} (C:d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem original_generator_weighted_sum (H:WholeSpaceGeneratorFluxes C)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (w:ℝ×(ℝ×ℝ)) :
    (C.originalPathField H).generator φ w=
      ∑i:Fin 4,generatorJetBoundedContinuous φ hφ hc i w*C.generatorCoefficientVector i w := by
  rw [C.originalPathField_generator_eq H]
  simp only [generatorJetBoundedContinuous_apply]
  norm_num [Fin.sum_univ_succ,spatialGeneratorJet,generatorCoefficientVector,wholeSpaceGenerator]
  ring

theorem timeGaussian_generator_weighted_sum (ε:ℝ)
    (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hc:HasCompactSupport φ) (w:ℝ×(ℝ×ℝ)) :
    C.timeGaussianGenerator ε φ w=
      (∑i:Fin 4,generatorJetBoundedContinuous φ hφ hc i w*
        C.timeGaussianCoefficient ε (C.generatorCoefficientVector i) w)+
        ε*generatorHeatBoundedContinuous φ hφ hc w := by
  simp only [generatorJetBoundedContinuous_apply,generatorHeatBoundedContinuous_apply]
  norm_num [Fin.sum_univ_succ,spatialGeneratorJet,generatorCoefficientVector,
    timeGaussianGenerator,timeGaussianCovariance,timeGaussianDrift]
  ring

/-- A single continuous approximation works for the original generator and,
eventually, for the actual localized generators on every dominated killed
occupation. All four coefficient errors and the added heat term are derived. -/
theorem original_generator_exists_continuous_diagonal_approximation
    (H:WholeSpaceGeneratorFluxes C) (φ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ)
    (hc:HasCompactSupport φ) (δ:ℝ) (hδ:0<δ) :
    ∃g:(ℝ×(ℝ×ℝ))→ᵇℝ,
      (∫w,|(C.originalPathField H).generator φ w-g w|
        ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))≤δ ∧
      ∀(ε:ℕ→ℝ), (∀m,0<ε m)→Tendsto ε atTop (𝓝 0)→
      ∀(P:ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (n:ℕ→ℕ),
        (∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
          (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ)))→
        ∀ᶠm in atTop,(∫w,|(C.localizedGaussianField H (ε m) (4*n m+3)).generator φ w-g w|
          ∂planarKilledOccupation d.T hT.le (P m) (2*((n m:ℝ)+1)) ⟨d.T,hT.le,le_rfl⟩)≤δ := by
  let J := generatorJetBoundedContinuous φ hφ hc
  let f := C.generatorCoefficientVector
  let q := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous
  let L := ∑i:Fin 4,‖J i‖
  have hL : 0≤L := Finset.sum_nonneg (fun i _=>norm_nonneg (J i))
  let e := δ/(4*(L+1))
  have he : 0<e := div_pos hδ (by positivity)
  have hsmall : 2*L*e≤δ/2 := by
    dsimp [e]
    apply (le_div_iff₀ (by norm_num: (0:ℝ)<2)).mpr
    field_simp
    nlinarith
  have ha (i:Fin 4) := C.occupation_exists_continuous_diagonal_approximation
    (f i) (C.generatorCoefficientVector_measurable H i)
      (C.generatorCoefficientVector_integrable_occupation H i) e he
  choose g herr happ using ha
  let G:(ℝ×(ℝ×ℝ))→ᵇℝ := ∑i:Fin 4,J i*g i
  have hG (w:ℝ×(ℝ×ℝ)) : G w=∑i:Fin 4,J i w*g i w := by simp [G]
  have hj (i:Fin 4) : Measurable (fun w=>J i w) := (J i).continuous.measurable
  have hjb (i:Fin 4) (w:ℝ×(ℝ×ℝ)) : ‖J i w‖≤‖J i‖ := (J i).norm_coe_le_norm w
  refine ⟨G,?_,?_⟩
  · simp_rw [C.original_generator_weighted_sum H φ hφ hc,hG]
    apply (finite_weighted_L1_error q (fun i w=>J i w) f (fun i w=>g i w) hj
      (fun i=>‖J i‖) hjb (C.generatorCoefficientVector_integrable_occupation H)
        (fun i=>(g i).integrable (μ:=q))).trans
    calc
      _ ≤ ∑i:Fin 4,‖J i‖*e := Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (herr i) (norm_nonneg _))
      _ = L*e := by rw [←Finset.sum_mul]
      _ ≤ δ := by nlinarith [mul_nonneg hL he.le]
  intro ε hε hlim P n hd
  let R := fun m=>2*((n m:ℝ)+1)
  have hev : ∀ᶠm in atTop,∀i:Fin 4,
      (∫w,|C.timeGaussianCoefficient (ε m) (f i) w-g i w|
        ∂planarKilledOccupation d.T hT.le (P m) (R m) ⟨d.T,hT.le,le_rfl⟩)≤2*e := by
    exact eventually_all.mpr (fun i=>happ i ε hε hlim P R hd)
  let heat := generatorHeatBoundedContinuous φ hφ hc
  have hhlim : Tendsto (fun m=>ε m*‖heat‖*d.T) atTop (𝓝 0) := by
    simpa only [zero_mul] using (hlim.mul_const ‖heat‖).mul_const d.T
  filter_upwards [hev,hhlim.eventually (Iio_mem_nhds (half_pos hδ))] with m hm hheat
  let μ := planarKilledOccupation d.T hT.le (P m) (R m) ⟨d.T,hT.le,le_rfl⟩
  let qε := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
    (C.timeGaussianLaw (ε m)) (C.timeGaussianLaw_continuous (ε m))
  have hdom : μ≤qε := C.timeGaussianKilledOccupation_le (ε m) (P m) (R m) (hd m) _
  have hfi (i:Fin 4) : Integrable (C.timeGaussianCoefficient (ε m) (f i)) μ :=
    (C.timeGaussianAverages_integrable_occupation H (ε m) (hε m) i).mono_measure hdom
  have hmass : qε.real univ=d.T := by
    simp only [qε,Measure.real,Measure.compProd_apply_univ,compactTimeMeasure,
      Measure.restrict_apply_univ,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hT.le]
  have hhi : Integrable (fun w=>ε m*heat w) qε := (heat.integrable (μ:=qε)).const_mul (ε m)
  have hhbound : (∫w,|ε m*heat w| ∂μ)≤ε m*‖heat‖*d.T := by
    calc
      _ ≤ ∫w,|ε m*heat w| ∂qε := integral_mono_measure hdom (ae_of_all _ (fun _=>abs_nonneg _)) hhi.abs
      _ ≤ ∫w,ε m*‖heat‖ ∂qε := by
        apply integral_mono hhi.abs (integrable_const _)
        intro w
        change |ε m*heat w|≤ε m*‖heat‖
        rw [abs_mul,abs_of_pos (hε m)]
        exact mul_le_mul_of_nonneg_left (heat.norm_coe_le_norm w) (hε m).le
      _ = _ := by rw [integral_const,hmass,smul_eq_mul]; ring
  let E := fun w=>(∑i:Fin 4,J i w*C.timeGaussianCoefficient (ε m) (f i) w)-
    (∑i:Fin 4,J i w*g i w)
  have hEi : Integrable E μ := by
    apply (integrable_finsetSum _ (fun i _=>(hfi i).bdd_mul (hj i).aestronglyMeasurable
      (ae_of_all _ (hjb i)))).sub
    exact integrable_finsetSum _ (fun i _=>((g i).integrable (μ:=μ)).bdd_mul
      (hj i).aestronglyMeasurable (ae_of_all _ (hjb i)))
  have hEb : (∫w,|E w| ∂μ)≤δ/2 := by
    apply (finite_weighted_L1_error μ (fun i w=>J i w)
      (fun i=>C.timeGaussianCoefficient (ε m) (f i)) (fun i w=>g i w) hj
        (fun i=>‖J i‖) hjb hfi (fun i=>(g i).integrable (μ:=μ))).trans
    calc
      _ ≤ ∑i:Fin 4,‖J i‖*(2*e) := Finset.sum_le_sum
        (fun i _=>mul_le_mul_of_nonneg_left (hm i) (norm_nonneg _))
      _ = 2*L*e := by rw [←Finset.sum_mul]; ring
      _ ≤ _ := hsmall
  rw [C.localizedGaussian_generator_error_integral_eq H (ε m) (n m) (P m) _ φ]
  have hfun (w:ℝ×(ℝ×ℝ)) : C.timeGaussianGenerator (ε m) φ w-G w=E w+ε m*heat w := by
    rw [C.timeGaussian_generator_weighted_sum (ε m) φ hφ hc,hG]
    dsimp [E,J,heat,f]
    ring
  simp_rw [hfun]
  calc
    _ ≤ ∫w,(|E w|+|ε m*heat w|) ∂μ :=
      integral_mono (hEi.add (hhi.mono_measure hdom)).abs
        (hEi.abs.add (hhi.mono_measure hdom).abs) (fun w=>abs_add_le _ _)
    _ = (∫w,|E w| ∂μ)+(∫w,|ε m*heat w| ∂μ) := integral_add hEi.abs (hhi.mono_measure hdom).abs
    _ ≤ δ := by linarith

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
