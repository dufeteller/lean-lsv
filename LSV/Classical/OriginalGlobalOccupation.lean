import LSV.Classical.OriginalGlobalLawCurve
import LSV.Classical.CenteredDensityMeasureSlices
import LSV.Classical.OriginalWholeSpaceDensity
import LSV.NarrowStrongDensityIdentification
import Mathlib.Probability.Kernel.Composition.WithDensity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Slice identities give the exact occupation measure of the same
continuous law curve. -/
theorem continuous_curve_occupation_eq_density
    (T : ℝ) (q : ℝ→ProbabilityMeasure (ℝ×ℝ)) (hq : Continuous q)
    (p : ℝ×(ℝ×ℝ)→ℝ) (hpm : Measurable p)
    (he : ∀ᵐ t ∂compactTimeMeasure T,(q t : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (p (t,z)))) :
    (compactTimeMeasure T) ⊗ₘ narrowContinuousKernel q hq=
      ((compactTimeMeasure T).prod volume).withDensity (fun w=>ENNReal.ofReal (p w)) := by
  let K:=(Kernel.const ℝ (volume : Measure (ℝ×ℝ))).withDensity
    (fun t z=>ENNReal.ofReal (p (t,z)))
  have hm : Measurable (Function.uncurry (fun t z=>ENNReal.ofReal (p (t,z)))):=hpm.ennreal_ofReal
  letI : IsSFiniteKernel K:=Kernel.IsSFiniteKernel.withDensity _ (fun _ _=>ENNReal.ofReal_ne_top)
  have hk : narrowContinuousKernel q hq=ᵐ[compactTimeMeasure T]K:=by
    filter_upwards [he] with t ht
    change (q t : Measure (ℝ×ℝ))=K t
    dsimp only [K]
    rw [Kernel.withDensity_apply (Kernel.const ℝ (volume : Measure (ℝ×ℝ))) hm t]
    exact ht
  rw [Measure.compProd_congr hk]
  dsimp only [K]
  rw [Measure.compProd_withDensity hm,Measure.compProd_const]

namespace OriginalLSVCoefficientValues

/-- Preserve any given strong density extraction, and construct a further
law extraction with its actual continuous curve, correct initial law and
EXACT occupation density. No continuous curve or solution is supplied. -/
theorem periodicEntropyFamily_global_curve_for_same_density
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ζ : ℕ→ℕ) (hζ : StrictMono ζ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hpm : Measurable p) (hp0 : ∀ w,0≤p w)
    (hpi : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hstrong : Tendsto (fun n=>∫ w,|d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (ζ n) w-p w|
      ∂((compactTimeMeasure d.T).prod volume)) atTop (𝓝 0)) :
    ∃ q : ℝ→ProbabilityMeasure (ℝ×ℝ),∃ hq : Continuous q,∃ σ : ℕ→ℕ,StrictMono σ ∧
      q 0=μ₀ ∧
      (∀ f : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
          ∂(d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) t : Measure (ℝ×ℝ)))
        (fun t=>∫ x,f x ∂(q t : Measure (ℝ×ℝ))) atTop) ∧
      (∀ᵐ t ∂compactTimeMeasure d.T,(q t : Measure (ℝ×ℝ))=
        volume.withDensity (fun z=>ENNReal.ofReal (p (t,z)))) ∧
      (compactTimeMeasure d.T) ⊗ₘ narrowContinuousKernel q hq=
        ((compactTimeMeasure d.T).prod volume).withDensity (fun w=>ENNReal.ofReal (p w)) := by
  obtain ⟨Q,σ,hσ,htests,hzero⟩:=d.periodicEntropyFamilyLaw_exists_common_subcurve
    hT lam hlam μ₀ hi₀ ζ hζ
  let q : ℝ→ProbabilityMeasure (ℝ×ℝ):=fun t=>Q (projIcc 0 d.T hT.le t)
  have hq : Continuous q:=Q.continuous.comp continuous_projIcc
  have he (t) (ht : t∈Icc 0 d.T) : q t=Q ⟨t,ht⟩:=by simp only [q,projIcc_of_mem _ ht]
  have htests' : ∀ f : (ℝ×ℝ)→ᵇℝ,TendstoUniformly
        (fun n (t : Icc (0:ℝ) d.T)=>∫ x,f x
          ∂(d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) t : Measure (ℝ×ℝ)))
        (fun t=>∫ x,f x ∂(q t : Measure (ℝ×ℝ))) atTop:=by
    intro f
    simpa only [he _ (Subtype.property _)] using htests f
  have hden : ∀ᵐ t ∂compactTimeMeasure d.T,(q t : Measure (ℝ×ℝ))=
      volume.withDensity (fun z=>ENNReal.ofReal (p (t,z))) := by
    apply density_slices_of_narrow_and_spaceTime_L1 (compactTimeMeasure d.T)
      (fun n t=>d.periodicEntropyFamilyLaw hT lam hlam.le μ₀ (ζ (σ n)) t) q
      (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (ζ (σ n))) p
      (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ _) hpi
      (fun n=>d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀ _)
      (ae_of_all _ hp0)
    · intro n
      let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
      exact (F.systems _).centeredLaw_density_measure_timewise
        (d.classicalScalarCurve_profile hT _ lam hlam.le μ₀) (F.limit _)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
        (fun f=>(htests' f).tendsto_at ⟨t,ht⟩)
    · exact hstrong.comp hσ.tendsto_atTop
  refine ⟨q,hq,σ,hσ,?_,htests',hden,continuous_curve_occupation_eq_density d.T q hq p hpm hden⟩
  rw [he 0 ⟨le_rfl,hT.le⟩]
  exact hzero

end OriginalLSVCoefficientValues
end
end LSV
