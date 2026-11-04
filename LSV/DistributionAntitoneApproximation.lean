import LSV.ScalarDistributionMollifier

open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology Convolution ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem entropyScalarMollify_ae_tendsto (f : ℝ → ℝ) (hf : Integrable f volume) :
    ∀ᵐ x, Tendsto (fun n => entropyScalarMollify n f x) atTop (𝓝 (f x)) := by
  apply ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := entropyScalarBump) (K := 2) ?_ ?_ hf.locallyIntegrable
  · exact tendsto_one_div_add_atTop_nhds_zero_nat
  · exact Eventually.of_forall (fun n => by
      change 1/((n:ℝ)+1) ≤ 2*(1/(2*((n:ℝ)+1)))
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp <;> norm_num)

/-- Positive distribution tests produce antitone smooth approximations on
any smaller interval whose kernel supports remain in the testing domain. -/
theorem local_distribution_mollify_antitone
    (f : ℝ → ℝ) (l r u v a b : ℝ) (hf : IntegrableOn f (Icc u v) volume)
    (hJ : Icc u v ⊆ Ioo l r)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, f t*deriv (φ : ℝ → ℝ) t)
    (n : ℕ) (hu : u+1/((n:ℝ)+1) ≤ a) (hv : b+1/((n:ℝ)+1) ≤ v) :
    AntitoneOn (entropyScalarMollify n ((Icc u v).indicator f)) (Icc a b) := by
  have hi : Integrable ((Icc u v).indicator f) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf
  have hc : ContDiff ℝ ∞ (entropyScalarMollify n ((Icc u v).indicator f)) :=
    (entropyScalarKernel_compact n).contDiff_convolution_left (lsmul ℝ ℝ)
      (entropyScalarKernel_smooth n) hi.locallyIntegrable
  apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hc.continuous.continuousOn
    (hc.differentiable (by simp)).differentiableOn
  intro x hx
  have hxab : x ∈ Icc a b := interior_subset hx
  apply local_distribution_mollify_deriv_nonpos f l r u v hf hJ hweak n x
  intro t ht
  have hball := entropyReflectedTest_support n x ht
  rw [Real.closedBall_eq_Icc] at hball
  constructor <;> linarith [hball.1,hball.2,hxab.1,hxab.2]

/-- A SINGLE full-measure set carries the order of the original L1 field.
No uncountable intersection of test-dependent exceptional sets is used. -/
theorem distribution_exists_ae_antitone_set
    (f : ℝ → ℝ) (l r u v : ℝ) (hf : IntegrableOn f (Icc u v) volume)
    (hJ : Icc u v ⊆ Ioo l r)
    (hweak : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ) ⊆ Ioo l r →
      (∀ t, 0 ≤ φ t) → 0 ≤ ∫ t, f t*deriv (φ : ℝ → ℝ) t) :
    ∃ S : Set ℝ, (∀ᵐ x, x ∈ S) ∧ AntitoneOn f (S ∩ Ioo u v) := by
  let fc := (Icc u v).indicator f
  have hi : Integrable fc volume := (integrable_indicator_iff measurableSet_Icc).mpr hf
  let S := {x | Tendsto (fun n => entropyScalarMollify n fc x) atTop (𝓝 (fc x))}
  have hS : ∀ᵐ x, x ∈ S := entropyScalarMollify_ae_tendsto fc hi
  refine ⟨S,hS,?_⟩
  intro x hx y hy hxy
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hn1 : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < x-u :=
    hsmall.eventually (gt_mem_nhds (sub_pos.mpr hx.2.1))
  have hn2 : ∀ᶠ n : ℕ in atTop, 1/((n:ℝ)+1) < v-y :=
    hsmall.eventually (gt_mem_nhds (sub_pos.mpr hy.2.2))
  have hb : ∀ᶠ n : ℕ in atTop, entropyScalarMollify n fc y ≤ entropyScalarMollify n fc x := by
    filter_upwards [hn1,hn2] with n hnu hnv
    have hm := local_distribution_mollify_antitone f l r u v x y hf hJ hweak n (by linarith) (by linarith)
    exact hm ⟨le_rfl,hxy⟩ ⟨hxy,le_rfl⟩ hxy
  have htx := hx.1
  have hty := hy.1
  change Tendsto (fun n => entropyScalarMollify n fc x) atTop (𝓝 (fc x)) at htx
  change Tendsto (fun n => entropyScalarMollify n fc y) atTop (𝓝 (fc y)) at hty
  have hh := le_of_tendsto_of_tendsto hty htx hb
  have hxJ : x ∈ Icc u v := ⟨hx.2.1.le,hx.2.2.le⟩
  have hyJ : y ∈ Icc u v := ⟨hy.2.1.le,hy.2.2.le⟩
  simpa only [fc,Set.indicator_of_mem hyJ,Set.indicator_of_mem hxJ] using hh
end
end LSV
