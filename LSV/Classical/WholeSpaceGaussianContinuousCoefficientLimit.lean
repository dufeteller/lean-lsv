import LSV.Classical.WholeSpaceGaussianContinuousCoefficientApproximation
import LSV.SpatialGaussianContinuousError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

theorem timeGaussianCoefficient_integrable_of_original_occupation
    (f:ℝ×(ℝ×ℝ)→ℝ) (hf:Measurable f)
    (hi:Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (e:ℝ) (he:0<e) :
    Integrable (C.timeGaussianCoefficient e f) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
      (C.timeGaussianLaw e) (C.timeGaussianLaw_continuous e)) := by
  have hh := C.timeGaussianCoefficient_occupation_contraction e he f (fun _=>0) hf
    measurable_const hi (integrable_const 0)
  have hz : C.timeGaussianCoefficient e (fun _=>0)=(fun _=>0) := by
    funext w
    simp [timeGaussianCoefficient,gaussianCoefficient,spatialGaussianConditionalWeight,spatialGaussianLawWeight]
  simpa only [hz,sub_zero] using hh.1

/-- Gaussian averaging of a bounded continuous space-time coefficient
converges to that coefficient in L1 of the actual smoothed occupation.
There is no lower bound on its density and no initial price moment. -/
theorem timeGaussian_continuous_coefficient_error_tendsto_zero
    (g:(ℝ×(ℝ×ℝ))→ᵇℝ) (ε:ℕ→ℝ) (hε:∀m,0<ε m)
    (he:Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun m=>∫w,|C.timeGaussianCoefficient (ε m) g w-g w|
      ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (C.timeGaussianLaw (ε m)) (C.timeGaussianLaw_continuous (ε m)))) atTop (𝓝 0) := by
  let ν := compactTimeMeasure d.T
  let q := ν⊗ₘ narrowContinuousKernel C.law C.continuous
  let R := fun e w=>spatialGaussianLawWeight (C.law w.1) (e*(1+w.1))
    (fun y=>g (w.1,y)) w.2-g w*C.timeGaussianDensity e w
  have hRm (e:ℝ) : Measurable (R e) :=
    (spatialGaussianLawWeight_variable_measurable C.law C.continuous
      (fun t=>e*(1+t)) (by fun_prop) g g.continuous.measurable).sub
        (g.continuous.measurable.mul (C.timeGaussianDensity_measurable e))
  have hRi (e:ℝ) (hp:0<e) : Integrable (R e) (ν.prod volume) := by
    have hV : ∀ᵐt∂ν,0<e*(1+t) := by
      filter_upwards [ae_restrict_mem (μ:=volume)
        (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))] with t ht
      exact mul_pos hp (by linarith [ht.1])
    have hg := spatialGaussianLawWeight_integrable_occupation_norm_le ν C.law C.continuous
      (fun t=>e*(1+t)) (by fun_prop) hV g g.continuous.measurable (g.integrable (μ:=q))
    have hd := (C.timeGaussianDensity_integrable_spacetime_mass e hp).1
    exact hg.1.sub (hd.bdd_mul g.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ g.norm_coe_le_norm))
  let gt := fun t:ℝ=>g.compContinuous (⟨fun y:ℝ×ℝ=>(t,y),by fun_prop⟩:C(ℝ×ℝ,ℝ×(ℝ×ℝ)))
  have hgt (t:ℝ) : ‖gt t‖≤‖g‖ := g.norm_compContinuous_le _
  have hbound (e:ℝ) (hp:0<e) (t:ℝ) (ht:t∈Icc (0:ℝ) d.T) :
      (∫z,|R e (t,z)|)≤2*‖g‖ := by
    have hh := spatialGaussian_continuous_commutator_uniform_bound (C.law t) (gt t)
      (e*(1+t)) (mul_pos hp (by linarith [ht.1]))
    exact hh.trans (mul_le_mul_of_nonneg_left (hgt t) (by norm_num))
  have hconv (t:ℝ) (ht:t∈Icc (0:ℝ) d.T) :
      Tendsto (fun m=>∫z,|R (ε m) (t,z)|) atTop (𝓝 0) := by
    exact spatialGaussian_continuous_commutator_tendsto_zero (C.law t) (gt t)
      (fun m=>ε m*(1+t)) (fun m=>mul_pos (hε m) (by linarith [ht.1]))
      (by simpa only [zero_mul] using he.mul_const (1+t))
  have hRL1 : Tendsto (fun m=>∫w,|R (ε m) w| ∂ν.prod volume) atTop (𝓝 0) := by
    have hfm (m:ℕ) : AEStronglyMeasurable (fun t:ℝ=>∫z:ℝ×ℝ,|R (ε m) (t,z)|) ν := by
      have hh : StronglyMeasurable (Function.uncurry (fun (t:ℝ) (z:ℝ×ℝ)=>|R (ε m) (t,z)|)) :=
        (continuous_abs.measurable.comp (hRm (ε m))).stronglyMeasurable
      exact hh.integral_prod_right.aestronglyMeasurable
    have hh := tendsto_integral_of_dominated_convergence (μ:=ν) (bound:=fun _=>2*‖g‖)
      hfm
      (integrable_const _) (fun m=>by
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))] with t ht
        rw [Real.norm_of_nonneg (integral_nonneg (fun _=>abs_nonneg _))]
        exact hbound (ε m) (hε m) t ht) (by
        filter_upwards [ae_restrict_mem (μ:=volume)
          (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T))] with t ht
        exact hconv t ht)
    have hprod (m) := integral_prod (μ:=ν) (ν:=(volume:Measure (ℝ×ℝ))) _ (hRi (ε m) (hε m)).abs
    simp_rw [hprod]
    simpa using hh
  have heq (e:ℝ) (hp:0<e) :
      (∫w,|C.timeGaussianCoefficient e g w-g w| ∂(ν⊗ₘ narrowContinuousKernel
        (C.timeGaussianLaw e) (C.timeGaussianLaw_continuous e)))=∫w,|R e w| ∂ν.prod volume := by
    let D := fun w=>C.timeGaussianCoefficient e g w-g w
    have hD : (fun w=>D w*C.timeGaussianDensity e w)=ᵐ[ν.prod volume] R e := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume)
        (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w ht
      dsimp only [D,R]
      rw [sub_mul,mul_comm (C.timeGaussianCoefficient e g w),C.timeGaussianCoefficient_flux e hp g w ht.1]
    rw [C.timeGaussianLaw_occupation e hp,
      integral_withDensity_ofReal _ (C.timeGaussianDensity e)
        (C.timeGaussianDensity_measurable e).aemeasurable]
    · apply integral_congr_ae
      filter_upwards [hD,Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume)
        (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w hw ht
      rw [←hw,abs_mul,abs_of_pos (C.timeGaussianDensity_positive e hp w ht.1),mul_comm]
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume)
        (measurableSet_Icc : MeasurableSet (Icc (0:ℝ) d.T)))] with w ht
      exact (C.timeGaussianDensity_positive e hp w ht.1).le
  exact hRL1.congr' (Eventually.of_forall (fun m=>(heq (ε m) (hε m)).symm))

/-- A single bounded continuous coefficient replaces the original Borel
one both on its occupation and on every sufficiently fine dominated
Gaussian approximation. The comparison is with the continuous function
itself, not with an unclosed family of smoothed tests. -/
theorem occupation_exists_continuous_diagonal_approximation
    (f:ℝ×(ℝ×ℝ)→ℝ) (hf:Measurable f)
    (hfi:Integrable f ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))
    (δ:ℝ) (hδ:0<δ) :
    ∃g:(ℝ×(ℝ×ℝ))→ᵇℝ,
      (∫w,|f w-g w| ∂((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel C.law C.continuous))≤δ ∧
      ∀(ε:ℕ→ℝ), (∀m,0<ε m)→Tendsto ε atTop (𝓝 0)→
      ∀(P:ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ)) (R:ℕ→ℝ),
        (∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (R m) s≤
          (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ)))→
        ∀ᶠm in atTop,(∫w,|C.timeGaussianCoefficient (ε m) f w-g w|
          ∂planarKilledOccupation d.T hT.le (P m) (R m) ⟨d.T,hT.le,le_rfl⟩)≤2*δ := by
  obtain ⟨g,hgm,hgc,hgi,herr,happrox⟩ :=
    C.occupation_exists_continuous_uniform_smoothed_approximation f hf hfi δ hδ
  obtain ⟨B,hB⟩ := hgm.bounded_above_of_compact_support hgc
  let G:(ℝ×(ℝ×ℝ))→ᵇℝ := BoundedContinuousFunction.ofNormedAddCommGroup g hgm B hB
  refine ⟨G,herr,?_⟩
  intro ε hε he P R hd
  have hcont := C.timeGaussian_continuous_coefficient_error_tendsto_zero G ε hε he
  filter_upwards [hcont.eventually (Iio_mem_nhds hδ)] with m hm
  let qε := (compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
    (C.timeGaussianLaw (ε m)) (C.timeGaussianLaw_continuous (ε m))
  have h₁ := (happrox (ε m) (hε m)).1
  have h₂ : Integrable (fun w=>C.timeGaussianCoefficient (ε m) g w-G w) qε :=
    (C.timeGaussianCoefficient_integrable_of_original_occupation g hgm.measurable hgi
      (ε m) (hε m)).sub (G.integrable (μ:=qε))
  have hi : Integrable (fun w=>C.timeGaussianCoefficient (ε m) f w-G w) qε := by
    convert h₁.1.add h₂ using 1
    funext w
    simp
  have htriangle : (∫w,|C.timeGaussianCoefficient (ε m) f w-G w| ∂qε)≤
      δ+(∫w,|C.timeGaussianCoefficient (ε m) G w-G w| ∂qε) := by
    calc
      _ ≤ ∫w,(|C.timeGaussianCoefficient (ε m) f w-C.timeGaussianCoefficient (ε m) g w|+
          |C.timeGaussianCoefficient (ε m) g w-G w|) ∂qε := by
        apply integral_mono hi.abs (h₁.1.abs.add h₂.abs)
        intro w
        exact abs_sub_le _ _ _
      _ = _ := integral_add h₁.1.abs h₂.abs
      _ ≤ _ := add_le_add h₁.2 le_rfl
  have hdom := C.timeGaussianKilledOccupation_le (ε m) (P m) (R m) (hd m) ⟨d.T,hT.le,le_rfl⟩
  exact (integral_mono_measure hdom (ae_of_all _ (fun _=>abs_nonneg _)) hi.abs).trans
    (htriangle.trans (by linarith))

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
