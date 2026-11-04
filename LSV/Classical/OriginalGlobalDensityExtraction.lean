import LSV.GlobalProbabilityDensityCompactness
import LSV.Classical.OriginalUniformSpaceTimeTails

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The same selected densities on one common physical space. -/
def periodicEntropyFamilyDensity (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) : ℝ×(ℝ×ℝ) → ℝ :=
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  (F.systems n).centeredDensity (F.limit n)

theorem periodicEntropyFamilyDensity_integrable (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) :
    Integrable (d.periodicEntropyFamilyDensity hT lam hlam μ₀ n)
      ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) := by
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  exact ((F.systems n).centeredDensity_integrable_nonnegative (F.limit n)).1.mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)

theorem periodicEntropyFamilyDensity_nonnegative (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) :
    ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
      0≤d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w := by
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  exact ((F.systems n).centeredDensity_integrable_nonnegative (F.limit n)).2.filter_mono
    (ae_mono (Measure.prod_mono Measure.restrict_le_self le_rfl))

theorem periodicEntropyFamilyDensity_unit_slices (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) :
    ∀ᵐ t ∂compactTimeMeasure d.T,
      (∫ z,d.periodicEntropyFamilyDensity hT lam hlam μ₀ n (t,z) ∂volume)=1 := by
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  have hm:=(F.systems n).centeredDensity_unit_mass_timewise
    (d.classicalScalarCurve_profile hT n lam hlam μ₀) (F.limit n)
  have hn:=Measure.ae_ae_of_ae_prod
    (d.periodicEntropyFamilyDensity_nonnegative hT lam hlam μ₀ n)
  filter_upwards [hm,hn] with t ht hp
  change (∫ z,(F.systems n).centeredDensity (F.limit n) (t,z) ∂volume)=1
  rw [←ht.2]
  apply integral_congr_ae
  exact hp.mono (fun z hz=>(abs_of_nonneg hz).symm)

/-- Local compactness is the sole still-open analytic input of this
assembly lemma. All whole-space tails, integrability, positivity and slice
masses are supplied by the actual constructed periodic family. -/
theorem periodicEntropyFamily_global_density_of_local_compactness
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (hlocal : ∀ δ : ℝ,0<δ→δ<d.T→∀ R : ℝ,0<R→
      TotallyBounded (range (fun n =>
        ((d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ n).restrict
          (s := Icc δ d.T ×ˢ Metric.closedBall (0:ℝ×ℝ) R)).toL1
          (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n)))) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ p : ℝ×(ℝ×ℝ)→ℝ,
      Measurable p ∧ (∀ w,0≤p w) ∧
      Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∀ᵐ t ∂compactTimeMeasure d.T,(∫ z,p (t,z) ∂volume)=1) ∧
      Tendsto (fun n => ∫ w,
        |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) ∧
      (∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),
        Tendsto (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)
          atTop (𝓝 (p w))) := by
  let ι:={z : ℝ×ℝ // 0<z.1 ∧ z.1<d.T ∧ 0<z.2}
  let A : ι→Set (ℝ×(ℝ×ℝ)):=fun z=>Icc z.val.1 d.T ×ˢ Metric.closedBall 0 z.val.2
  apply global_probability_density_subsequence (compactTimeMeasure d.T) volume
    (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀)
    (d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀)
    (d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀)
    (d.periodicEntropyFamilyDensity_unit_slices hT lam hlam.le μ₀) A
    (fun _=>measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet)
  · intro z
    exact hlocal z.val.1 z.property.1 z.property.2.1 z.val.2 z.property.2.2
  · intro ε hε
    obtain ⟨δ,hδ,hδT,R,hR,hb⟩ :=
      d.periodicEntropyFamily_uniform_space_time_tail hT lam hlam μ₀ hi₀ ε hε
    exact ⟨⟨(δ,R),hδ,hδT,hR⟩,hb⟩

end OriginalLSVCoefficientValues
end
end LSV
