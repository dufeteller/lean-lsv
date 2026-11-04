import LSV.ActualEntropyJLimit
import LSV.ActualEntropyHxTimeLimit
import LSV.ActualEntropyVariationalConnection

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Passing an active-time L1 limit through a genuine compact time test.
The global integral outside the active cylinder vanishes by test support. -/
theorem active_source_test_limit (T : ℝ) (hT : 0<T)
    (fn : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (hi : ∀ n, Integrable (fn n) (activeTimeMeasure T))
    (hf : Integrable f (activeTimeMeasure T))
    (hc : Tendsto (fun n => ∫ t, |fn n t-f t| ∂activeTimeMeasure T) atTop (𝓝 0))
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 T) :
    Tendsto (fun n => ∫ t, φ t*fn n t) atTop (𝓝 (∫ t, φ t*f t)) := by
  obtain ⟨B,hB⟩ := (φ.property.2.isCompact_range φ.property.1.continuous).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (range (φ : ℝ → ℝ)))
  have ht := l1_test_integral_tendsto fn f (φ : ℝ → ℝ) (max B 0) hi hf
    φ.property.1.continuous.measurable.aestronglyMeasurable (le_max_right _ _)
    (ae_of_all _ (fun t => (hB _ (mem_range_self t)).trans (le_max_left _ _))) hc
  have hlocal (F : ℝ → ℝ) : (∫ t, φ t*F t)=∫ t, F t*φ t ∂activeTimeMeasure T := by
    simp_rw [mul_comm (φ _) (F _)]
    rw [scalar_supported_integral_eq_interval F _ 0 T hT.le
      ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)),
      intervalIntegral.integral_of_le hT.le]
    rfl
  simpa only [hlocal] using ht

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

def limitEntropySource (L : S.StrongDensityLimit) (t : ℝ) : ℝ :=
  (2*S.limitEntropyHSource L t+S.limitEntropyJSource L t/2+S.limitEntropyHxSource L t/2)/(1-g.rhoStar)

theorem entropySource_components (n : ℕ) (t : ℝ) :
    S.entropySource n t =
      (2*S.entropyHSource n t+S.entropyJSource n t/2+S.entropyHxSource n t/2)/(1-g.rhoStar) := by
  by_cases ht : t ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1))
  · obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht
    change finiteCellStep (g.tau (n+1)) _ t =
      (2*finiteCellStep (g.tau (n+1)) _ t+finiteCellStep (g.tau (n+1)) _ t/2+
        finiteCellStep (g.tau (n+1)) _ t/2)/(1-g.rhoStar)
    simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
    rfl
  · change finiteCellStep (g.tau (n+1)) _ t =
      (2*finiteCellStep (g.tau (n+1)) _ t+finiteCellStep (g.tau (n+1)) _ t/2+
        finiteCellStep (g.tau (n+1)) _ t/2)/(1-g.rhoStar)
    simp_rw [finiteCellStep_outside _ (g.tau_positive _ (Nat.succ_pos n)).le _ t ht]
    simp

private theorem source_combination_test_integral (H J X : ℝ → ℝ)
    (hH : Integrable H (activeTimeMeasure g.T)) (hJ : Integrable J (activeTimeMeasure g.T))
    (hX : Integrable X (activeTimeMeasure g.T)) (φ : scalarCompactTests)
    (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) :
    (∫ t, φ t*((2*H t+J t/2+X t/2)/(1-g.rhoStar))) =
      (2*(∫ t, φ t*H t)+(∫ t, φ t*J t)/2+(∫ t, φ t*X t)/2)/(1-g.rhoStar) := by
  obtain ⟨B,hB⟩ := (φ.property.2.isCompact_range φ.property.1.continuous).exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun x : ℝ => x) (range (φ : ℝ → ℝ)))
  have hb : ∀ᵐ t ∂activeTimeMeasure g.T, ‖φ t‖≤max B 0 :=
    ae_of_all _ (fun t => (hB _ (mem_range_self t)).trans (le_max_left _ _))
  have hφ := φ.property.1.continuous.measurable.aestronglyMeasurable (μ:=activeTimeMeasure g.T)
  have hiH := hH.bdd_mul hφ hb
  have hiJ := hJ.bdd_mul hφ hb
  have hiX := hX.bdd_mul hφ hb
  have hlocal (F : ℝ → ℝ) : (∫ t, φ t*F t)=∫ t, φ t*F t ∂activeTimeMeasure g.T := by
    have he := scalar_supported_integral_eq_interval F (φ : ℝ → ℝ) 0 g.T g.positive_T.le
      ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self))
    simp_rw [mul_comm (φ _) (F _)]
    rw [he,intervalIntegral.integral_of_le g.positive_T.le]
    rfl
  simp_rw [hlocal]
  have he : (fun t => φ t*((2*H t+J t/2+X t/2)/(1-g.rhoStar))) =
      (fun t => (2*(φ t*H t)+(φ t*J t)/2+(φ t*X t)/2)/(1-g.rhoStar)) := by
    funext t; ring
  erw [he,integral_div,integral_add ((hiH.const_mul 2).add (hiJ.div_const 2)) (hiX.div_const 2),
    integral_add (hiH.const_mul 2) (hiJ.div_const 2),integral_const_mul,integral_div,integral_div]

/-- Source convergence in the variational entropy passage is now DERIVED
from actual H/J/Hx limits for this SAME constructed density. -/
theorem actual_entropy_source_test_limit (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) :
    Tendsto (fun j => ∫ t, φ t*S.entropySource (L.index j) t)
      atTop (𝓝 (∫ t, φ t*S.limitEntropySource L t)) := by
  have hH := S.actual_entropyH_source_time_L1 hg L
  have hJ := S.actual_entropyJ_source_time_L1 hg L
  have hX := S.actual_entropyHx_source_time_L1 hg L
  have hiH (j : ℕ) : Integrable (S.entropyHSource (L.index j)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hiJ (j : ℕ) : Integrable (S.entropyJSource (L.index j)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hiX (j : ℕ) : Integrable (S.entropyHxSource (L.index j)) (activeTimeMeasure g.T) :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hHc : Tendsto (fun j => ∫ t, |S.entropyHSource (L.index j) t-S.limitEntropyHSource L t|
      ∂activeTimeMeasure g.T) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _ hH.2
    intro j
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun _ => abs_nonneg _))
      (((finiteCellStep_integrable _ _).sub hH.1).abs)
  have hHt := active_source_test_limit g.T g.positive_T _ _ hiH
    (hH.1.mono_measure Measure.restrict_le_self) hHc φ hs
  have hJt := active_source_test_limit g.T g.positive_T _ _ hiJ hJ.1 hJ.2 φ hs
  have hXt := active_source_test_limit g.T g.positive_T _ _ hiX hX.1 hX.2 φ hs
  have hh := (((hHt.const_mul 2).add (hJt.div_const 2)).add (hXt.div_const 2)).div_const (1-g.rhoStar)
  have hn (j : ℕ) : (∫ t, φ t*S.entropySource (L.index j) t)=
      (2*(∫ t, φ t*S.entropyHSource (L.index j) t)+(∫ t, φ t*S.entropyJSource (L.index j) t)/2+
        (∫ t, φ t*S.entropyHxSource (L.index j) t)/2)/(1-g.rhoStar) := by
    simp_rw [S.entropySource_components]
    exact source_combination_test_integral (g:=g) _ _ _ (hiH j) (hiJ j) (hiX j) φ hs
  have hl : (∫ t, φ t*S.limitEntropySource L t)=
      (2*(∫ t, φ t*S.limitEntropyHSource L t)+(∫ t, φ t*S.limitEntropyJSource L t)/2+
        (∫ t, φ t*S.limitEntropyHxSource L t)/2)/(1-g.rhoStar) :=
    source_combination_test_integral (g:=g) _ _ _ (hH.1.mono_measure Measure.restrict_le_self) hJ.1 hX.1 φ hs
  simpa only [hn,hl] using hh

/-- Both entropy and full source convergence are discharged. Actual dual
energy convergence and weak-dissipation identification remain explicit. -/
theorem selected_variational_limit_with_identified_sources {Φ : Type*} [Nonempty Φ]
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T)
    (hp : ∀ t, 0≤φ t) (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ)
    (hQ : ∀ ψ, Tendsto (fun j => Qn j ψ) atTop (𝓝 (Q ψ)))
    (hdual : ∀ j ψ, Qn j ψ≤∫ t, φ t*S.entropyDissipation (L.index j) t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      ((1-g.rhoStar)/8)*sSup (range Q)≤∫ t, φ t*S.limitEntropySource L t :=
  S.selected_variational_limit_with_identified_entropy hg L φ hs hp _ Qn Q
    (S.actual_entropy_source_test_limit hg L φ hs) hQ hdual
end SelectedFiniteDensitySequence
end
end LSV
