import LSV.LpFunctionalLocalCompatibility
import LSV.LpLocalDensityGluing

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- The Lr representation extends to a countable increasing cover of finite
measure, with the same global norm bound. This covers the whole-space
space-time cylinders used in LSV. Representation is stated for bounded
measurable tests supported in one member of the cover; no gradient or
compatibility of local representatives is an input. -/
theorem lpFunctional_exists_power_density_on_cover
    (A : ℕ→Set Ω) (hA : ∀ n,MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n,A n=univ) (hfin : ∀ n,μ (A n)<∞)
    (r s : ℝ) (hrs : r.HolderConjugate s) [Fact (1≤ENNReal.ofReal s)]
    (Λ : Lp ℝ (ENNReal.ofReal s) μ →L[ℝ] ℝ) :
    ∃ G : Ω→ℝ,Measurable G ∧ MemLp G (ENNReal.ofReal r) μ ∧
      Integrable (fun z=>|G z|^r) μ ∧ (∫ z,|G z|^r ∂μ)≤‖Λ‖^r ∧
      ∀ (f : Ω→ℝ),Measurable f →
        (∃ C : ℝ,0≤C ∧ ∀ z,|f z|≤C) →
        (∃ n,Function.support f⊆A n) →
        ∀ hf : MemLp f (ENNReal.ofReal s) μ,
          Λ (hf.toLp f)=(∫ z,G z*f z ∂μ) := by
  let q := ENNReal.ofReal s
  have hfinite (n : ℕ) : IsFiniteMeasure (μ.restrict (A n)) :=
    ⟨by simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hfin n⟩
  let F (n : ℕ) := lpFunctionalRestriction μ q (A n) (hA n) Λ
  have hloc (n : ℕ) : ∃ D : Ω→ℝ,Measurable D ∧ Integrable D (μ.restrict (A n)) ∧
      Integrable (fun z=>|D z|^r) (μ.restrict (A n)) ∧
      (∫ z in A n,|D z|^r ∂μ)≤‖Λ‖^r ∧
      ∀ (U : Set Ω) (hU : MeasurableSet U),
        (∫ z in U,D z ∂μ.restrict (A n)) = F n
          (indicatorConstLp q hU (by
            rw [Measure.restrict_apply hU]
            exact (lt_of_le_of_lt (measure_mono inter_subset_right) (hfin n)).ne) (1:ℝ)) := by
    letI := hfinite n
    let m := lpFunctionalSignedMeasure (μ.restrict (A n)) q ENNReal.ofReal_ne_top (F n)
    let D := m.rnDeriv (μ.restrict (A n))
    have hDm : Measurable D := m.measurable_rnDeriv _
    have hDi : Integrable D (μ.restrict (A n)) := m.integrable_rnDeriv _
    have hset (U : Set Ω) (hU : MeasurableSet U) : (∫ z in U,D z ∂μ.restrict (A n)) =
        F n (indicatorConstLp q hU (measure_ne_top (μ.restrict (A n)) U) (1:ℝ)) := by
      have he := congrArg (fun v : SignedMeasure Ω=>v U)
        (m.withDensityᵥ_rnDeriv_eq (μ.restrict (A n))
          (lpFunctionalSignedMeasure_absolutelyContinuous (μ.restrict (A n)) q ENNReal.ofReal_ne_top (F n)))
      rw [withDensityᵥ_apply hDi hU] at he
      exact he.trans (lpFunctionalSignedMeasure_apply (μ.restrict (A n)) q ENNReal.ofReal_ne_top (F n) U hU)
    obtain ⟨hpow,hbound⟩ := lpFunctional_density_power_bound (μ.restrict (A n)) r s hrs (F n) D hDm hDi hset
    exact ⟨D,hDm,hDi,hpow,hbound.trans (Real.rpow_le_rpow (norm_nonneg _)
      (lpFunctionalRestriction_norm_le μ q (A n) (hA n) Λ) hrs.nonneg),hset⟩
  choose D hDm hDi hDpow hDb hDset using hloc
  have hc (n m : ℕ) (hnm : n≤m) : D n =ᵐ[μ.restrict (A n)] D m :=
    lpFunctional_local_densities_compatible μ q Λ (A n) (A m) (hA n) (hA m)
      (hmono hnm) (hfin n) (hfin m) (D n) (D m) (hDi n) (hDi m) (hDset n) (hDset m)
  obtain ⟨G,hGm,hG,hGi,hGb,hGn⟩ := local_lp_densities_glue μ A hA hmono hcover D hDm
    r hrs.pos (‖Λ‖^r) hDpow hDb hc
  refine ⟨G,hGm,hG,hGi,hGb,?_⟩
  rintro f hfm ⟨C,hC,hfb⟩ ⟨n,hfn⟩ hf
  letI := hfinite n
  have hfloc : MemLp f q (μ.restrict (A n)) := hf.mono_measure Measure.restrict_le_self
  have hrep := lpFunctional_bounded_representation (μ.restrict (A n)) q ENNReal.ofReal_ne_top
    (F n) (D n) (hDi n) (hDset n) f hfm C hC hfb hfloc
  have hext : lpZeroExtension μ q (A n) (hA n) (hfloc.toLp f)=hf.toLp f := by
    apply Lp.ext
    have ha := (ae_restrict_iff' (hA n)).mp hfloc.coeFn_toLp
    filter_upwards [lpZeroExtension_coeFn μ q (A n) (hA n) (hfloc.toLp f),ha,hf.coeFn_toLp]
      with z h1 h2 h3
    rw [h1,h3]
    by_cases hz:z∈A n
    · rw [indicator_of_mem hz,h2 hz]
    · rw [indicator_of_notMem hz]
      exact (Function.notMem_support.mp (fun h=>hz (hfn h))).symm
  change Λ (lpZeroExtension μ q (A n) (hA n) (hfloc.toLp f))=_ at hrep
  rw [hext] at hrep
  rw [hrep]
  have hsame : (∫ z in A n,D n z*f z ∂μ)=(∫ z in A n,G z*f z ∂μ) :=
    integral_congr_ae ((hGn n).symm.mono (fun z hz=>congrArg (fun v : ℝ=>v*f z) hz))
  rw [hsame,←integral_indicator (hA n)]
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by
    by_cases hz:z∈A n
    · rw [indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      change 0=G z*f z
      rw [Function.notMem_support.mp (fun h=>hz (hfn h)),mul_zero])

end
end LSV
