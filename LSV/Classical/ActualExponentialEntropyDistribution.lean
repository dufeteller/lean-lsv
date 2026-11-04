import LSV.ActualExponentialEntropyDistribution
import LSV.Classical.SelectedExponentialEntropyBudget

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Finite coercivity passes as nonlinear damping in the actual entropy
inequality. No convergence of the finite dissipations is assumed. -/
theorem exponential_entropy_distribution_of_cells (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (Q : ℝ) (hQ : 0<Q)
    (hcells : ∀ n, ∀ᵐ t ∂activeTimeMeasure g.T, Real.log 2≤S.entropy n t →
      Real.exp (2*S.entropy n t)≤4*Q*S.entropyDissipation n t)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T) (hp : ∀ t, 0≤φ t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      (((1-g.rhoStar)/8)/(4*Q))*(∫ t, φ t*Real.exp (2*S.limitConditionalEntropy L t) ∂activeTimeMeasure g.T)≤
      (∫ t, φ t*S.limitEntropySource L t)+
        (((1-g.rhoStar)/8)/Q)*(∫ t, φ t ∂activeTimeMeasure g.T) := by
  let μ := activeTimeMeasure g.T
  let c := (1-g.rhoStar)/8
  let k := c/(4*Q)
  have hc : 0<c := by dsimp [c]; linarith [g.rhoStar_lt_one]
  have hk : 0<k := div_pos hc (by positivity)
  obtain ⟨C,hC,hest⟩ := S.selected_entropy_distribution_estimate hg
  obtain ⟨K,hK,hn⟩ := hest φ hs hp
  obtain ⟨M,hM⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hbφ : ∀ᵐ t ∂μ, ‖φ t‖≤M := ae_of_all _ hM
  have hφm : AEStronglyMeasurable (φ : ℝ → ℝ) μ := φ.property.1.continuous.aestronglyMeasurable
  have hiD (n : ℕ) : Integrable (S.entropyDissipation n) μ :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  have hiExp (n : ℕ) : Integrable (fun t => φ t*Real.exp (2*S.entropy n t)) μ :=
    (S.selected_exponential_entropy_integrable Q hQ hcells n).bdd_mul hφm hbφ
  have hiφ : Integrable (φ : ℝ → ℝ) μ :=
    (integrable_const M).mono' hφm hbφ
  let d := fun n => -(∫ t, deriv (φ : ℝ → ℝ) t*S.entropy n t)
  let b := fun n => ∫ t, φ t*S.entropySource n t
  let err := fun n => (K:ℝ)*g.tau (n+1)*C
  let dlim := -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)
  let blim := ∫ t, φ t*S.limitEntropySource L t
  let U := fun j => (b (L.index j)+err (L.index j)-d (L.index j)+(c/Q)*(∫ t, φ t ∂μ))/k
  let Ulim := (blim-dlim+(c/Q)*(∫ t, φ t ∂μ))/k
  have hU : Tendsto U atTop (𝓝 Ulim) := by
    have ht := ((S.actual_entropy_source_test_limit hg L φ hs).add
      ((selected_entropy_residual_tendsto (g:=g) K C).comp L.strict_index.tendsto_atTop)).sub
      (S.actual_entropy_time_test_limit L φ hs)
    simpa only [add_zero,U,Ulim,b,err,d,blim,dlim,Function.comp_def] using (ht.add_const ((c/Q)*(∫ t, φ t ∂μ))).div_const k
  have hupper (j : ℕ) : (∫ t, φ t*Real.exp (2*S.entropy (L.index j) t) ∂μ)≤U j := by
    let n := L.index j
    have hiφD := (hiD n).bdd_mul hφm hbφ
    have hmono := integral_mono_ae (hiExp n)
      ((hiφ.const_mul 4).add (hiφD.const_mul (4*Q)))
      ((S.selected_exponential_entropy_bound Q hQ hcells n).mono (fun t ht => by
        have hh := mul_le_mul_of_nonneg_left ht (hp t)
        change φ t*Real.exp (2*S.entropy n t)≤4*φ t+4*Q*(φ t*S.entropyDissipation n t)
        nlinarith))
    change (∫ t, φ t*Real.exp (2*S.entropy n t) ∂μ)≤
      ∫ t, 4*φ t+4*Q*(φ t*S.entropyDissipation n t) ∂μ at hmono
    rw [integral_add (hiφ.const_mul 4) (hiφD.const_mul (4*Q)),integral_const_mul,integral_const_mul] at hmono
    have he : k*(4*(∫ t, φ t ∂μ)+4*Q*(∫ t, φ t*S.entropyDissipation n t ∂μ))=
        (c/Q)*(∫ t, φ t ∂μ)+c*(∫ t, φ t*S.entropyDissipation n t ∂μ) := by
      dsimp [k]; field_simp <;> ring
    have hmult := mul_le_mul_of_nonneg_left hmono hk.le
    rw [he] at hmult
    have hlocal : (∫ t, φ t*S.entropyDissipation n t)=
        ∫ t, φ t*S.entropyDissipation n t ∂μ := by
      simp_rw [mul_comm (φ _)]
      rw [scalar_supported_integral_eq_interval _ _ 0 g.T g.positive_T.le
        ((subset_tsupport _).trans (hs.trans Ioo_subset_Icc_self)),intervalIntegral.integral_of_le g.positive_T.le]
      rfl
    have hh := hn n
    rw [hlocal] at hh
    change d n+c*(∫ t, φ t*S.entropyDissipation n t ∂μ)≤b n+err n at hh
    apply (le_div_iff₀ hk).mpr
    change (∫ t, φ t*Real.exp (2*S.entropy n t) ∂μ)*k≤_
    nlinarith
  have hE := S.actual_conditional_entropy_time_L1 L
  have hiE (j : ℕ) : Integrable (S.entropy (L.index j)) μ :=
    (finiteCellStep_integrable _ _).mono_measure Measure.restrict_le_self
  obtain ⟨ns,hns,hae⟩ := exists_subsequence_ae_of_L1 (fun j => S.entropy (L.index j))
    (S.limitConditionalEntropy L) hiE hE.1 hE.2
  have hfmeas : AEStronglyMeasurable (fun t => φ t*Real.exp (2*S.limitConditionalEntropy L t)) μ :=
    hφm.mul (Real.continuous_exp.comp_aestronglyMeasurable (hE.1.aestronglyMeasurable.const_mul 2))
  have hFatou := nonnegative_fatou_moving_bound
    (fun j t => φ t*Real.exp (2*S.entropy (L.index (ns j)) t))
    (fun t => φ t*Real.exp (2*S.limitConditionalEntropy L t))
    (U ∘ ns) Ulim (fun j => hiExp _) hfmeas
    (fun j => ae_of_all _ (fun t => mul_nonneg (hp t) (Real.exp_pos _).le))
    (ae_of_all _ (fun t => mul_nonneg (hp t) (Real.exp_pos _).le))
    (fun j => hupper _) (hU.comp hns.tendsto_atTop)
    (hae.mono (fun t ht => (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul 2)).const_mul (φ t)))
  have hh := (le_div_iff₀ hk).mp hFatou.2
  change (∫ t, φ t*Real.exp (2*S.limitConditionalEntropy L t) ∂μ)*k≤
    blim-dlim+(c/Q)*(∫ t, φ t ∂μ) at hh
  change dlim+k*(∫ t, φ t*Real.exp (2*S.limitConditionalEntropy L t) ∂μ)≤
    blim+(c/Q)*(∫ t, φ t ∂μ)
  linarith

/-- Actual fixed-torus nonlinear entropy damping, with all finite coercivity
premises discharged from the solved construction. -/
theorem actual_exponential_entropy_distribution (hg : g.SmoothFactorTimeProfile)
    (hL : 1≤g.initial.Ly) (L : S.StrongDensityLimit) :
    ∃ Q : ℝ, 0<Q ∧ ∀ φ : scalarCompactTests,
      tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T → (∀ t, 0≤φ t) →
      -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
        (((1-g.rhoStar)/8)/(4*Q))*(∫ t, φ t*Real.exp (2*S.limitConditionalEntropy L t) ∂activeTimeMeasure g.T)≤
        (∫ t, φ t*S.limitEntropySource L t)+
          (((1-g.rhoStar)/8)/Q)*(∫ t, φ t ∂activeTimeMeasure g.T) := by
  obtain ⟨Q,hQ,hcells⟩ := S.actual_selected_entropy_threshold_coercivity hg hL
  exact ⟨Q,hQ,fun φ hs hp => S.exponential_entropy_distribution_of_cells hg L Q hQ hcells φ hs hp⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
