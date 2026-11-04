import LSV.Classical.OriginalUniformJointTightness
import LSV.Classical.CenteredDensityTimewise
import LSV.Classical.OriginalPeriodicEntropyFamily

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Uniform L1 spatial tails for the actual centred zero extensions. The
radius is chosen before the torus index, weak limit and time. -/
theorem classical_actual_uniform_centered_density_tail (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℝ, 0<R ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      (∀ᵐ t ∂compactTimeMeasure d.T,
        ∫ z in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ,|S.centeredDensity L (t,z)| ∂volume≤ε) ∧
      (∫ t, ∫ z in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ,|S.centeredDensity L (t,z)| ∂volume
        ∂compactTimeMeasure d.T)≤d.T*ε := by
  obtain ⟨R,hR,hbound⟩:=d.classical_actual_uniform_joint_tail hT lam hlam μ₀ hi₀ ε hε
  refine ⟨R,hR,?_⟩
  intro n
  dsimp only
  intro S L
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let A : Set (ℝ×ℝ):=(Icc (-R) R ×ˢ Icc (-R) R)ᶜ
  have hA : MeasurableSet A:=(measurableSet_Icc.prod measurableSet_Icc).compl
  have he:=S.centeredDensity_L1_set_mass_timewise hg L A hA
  have htail : ∀ᵐ t ∂compactTimeMeasure d.T,
      ∫ z in A,|S.centeredDensity L (t,z)| ∂volume≤ε := by
    filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t het ht
    rw [het.2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound n S L t ht)).trans_eq
      (ENNReal.toReal_ofReal hε.le)
  refine ⟨htail,?_⟩
  have hi : Integrable (fun w : ℝ×(ℝ×ℝ)=>|S.centeredDensity L w|)
      ((compactTimeMeasure d.T).prod ((volume : Measure (ℝ×ℝ)).restrict A)) :=
    (S.centeredDensity_integrable_nonnegative L).1.abs.mono_measure
      (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hii:=hi.integral_prod_left
  have hb:=integral_mono_ae hii (integrable_const ε) htail
  have hvol : (compactTimeMeasure d.T).real univ=d.T := by
    simp [compactTimeMeasure,Measure.real,Real.volume_Icc,hT.le]
  simpa only [integral_const,hvol,smul_eq_mul] using hb

/-- The fixed family selected before all later parameters has the same
uniform whole-space L1 tails; no new solution is selected here. -/
theorem periodicEntropyFamily_uniform_centered_density_tail
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (ε : ℝ) (hε : 0<ε) :
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    ∃ R : ℝ, 0<R ∧ ∀ n : ℕ,
      (∀ᵐ t ∂compactTimeMeasure d.T,
        ∫ z in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ,
          |(F.systems n).centeredDensity (F.limit n) (t,z)| ∂volume≤ε) ∧
      (∫ t,∫ z in (Icc (-R) R ×ˢ Icc (-R) R)ᶜ,
          |(F.systems n).centeredDensity (F.limit n) (t,z)| ∂volume
        ∂compactTimeMeasure d.T)≤d.T*ε := by
  intro F
  obtain ⟨R,hR,hb⟩:=d.classical_actual_uniform_centered_density_tail hT lam hlam μ₀ hi₀ ε hε
  exact ⟨R,hR,fun n=>hb n (F.systems n) (F.limit n)⟩

end OriginalLSVCoefficientValues
end
end LSV
