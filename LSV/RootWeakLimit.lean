import LSV.RootRegularization

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Local L¹ integrability of the root follows from p∈L¹, not from an
additional root moment. Finite measure is used only for local domains. -/
theorem integrable_density_root (p : Ω → ℝ) (α : ℝ)
    (hp : Integrable p μ) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) : Integrable (fun x => (p x)^α) μ := by
  apply ((integrable_const (1 : ℝ)).add hp).mono'
    (hp.aemeasurable.pow_const α).aestronglyMeasurable
  filter_upwards [hp0] with x hx
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx α), Pi.add_apply]
  exact rpow_le_one_add (p x) α hx hα hα1

theorem integrable_regularized_root (p : Ω → ℝ) (α ε : ℝ)
    (hp : Integrable p μ) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Integrable (fun x => regularizedRoot α ε (p x)) μ := by
  apply (hp.add (integrable_const (3 : ℝ))).mono'
    (((hp.aemeasurable.add_const ε).pow_const α).aestronglyMeasurable.sub aestronglyMeasurable_const)
  filter_upwards [hp0] with x hx
  simp only [Real.norm_eq_abs, Pi.add_apply]
  exact regularizedRoot_abs_bound α ε (p x) hx hε hε1 hα hα1

/-- Strong local convergence of the regularized roots, including p=0. -/
theorem regularizedRoot_L1 (p : Ω → ℝ) (α : ℝ)
    (hp : Integrable p μ) (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hα : 0 < α) (hα1 : α ≤ 1)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |regularizedRoot α (ε n) (p x)-(p x)^α| ∂μ)
      atTop (𝓝 0) := by
  have hroot := integrable_density_root p α hp hp0 hα.le hα1
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (f := fun _ : Ω => (0 : ℝ)) (fun x => 2*p x+4)
    (fun n => ((integrable_regularized_root p α (ε n) hp hp0 hα.le hα1 (hε0 n) (hε1 n)).aestronglyMeasurable.sub
      hroot.aestronglyMeasurable).norm)
    ((hp.const_mul 2).add (integrable_const (4 : ℝ)))
    (fun n => by
      filter_upwards [hp0] with x hx
      have h1 := regularizedRoot_abs_bound α (ε n) (p x) hx (hε0 n) (hε1 n) hα.le hα1
      have h2 := rpow_le_one_add (p x) α hx hα.le hα1
      have h3 := Real.rpow_nonneg hx α
      simp only [Real.norm_eq_abs, abs_abs, Pi.sub_apply]
      have hh := abs_sub (regularizedRoot α (ε n) (p x)) ((p x)^α)
      rw [abs_of_nonneg h3] at hh
      linarith)
    (ae_of_all _ (fun x => by
      simpa using ((regularizedRoot_tendsto α (p x) hα ε hε).sub_const ((p x)^α)).abs))
  simpa only [integral_zero, Pi.sub_apply, Real.norm_eq_abs] using ht

/-- The candidate rth-power estimate supplies its local L¹ integrability.
Thus that limit-step premise follows from the book's r-moment estimates. -/
theorem integrable_of_abs_rpow (G : Ω → ℝ) (r : ℝ) (hr : 1 ≤ r)
    (hG : AEStronglyMeasurable G μ) (hi : Integrable (fun x => |G x|^r) μ) :
    Integrable G μ := by
  apply ((integrable_const (1 : ℝ)).add hi).mono' hG
  exact ae_of_all _ (fun x => by
    simp only [Real.norm_eq_abs, Pi.add_apply]
    by_cases hx : |G x| ≤ 1
    · linarith [Real.rpow_nonneg (abs_nonneg (G x)) r]
    · linarith [Real.self_le_rpow_of_one_le (le_of_lt (lt_of_not_ge hx)) hr])

/-- LIMIT STEP ONLY of the weak root chain rule. The regularized weak identities
are explicit premises. The bounded-C¹ Sobolev composition theorem producing
those identities from an arbitrary weak derivative is NOT proved by this lemma.
This distinction prevents circular use of the desired chain rule. -/
theorem regularized_root_test_limit
    (p D φ divφ : Ω → ℝ) (α : ℝ)
    (hp : Integrable p μ) (hD : AEStronglyMeasurable D μ)
    (hp0 : ∀ᵐ x ∂μ, 0 ≤ p x) (hzero : ∀ᵐ x ∂μ, p x = 0 → D x = 0)
    (hα : 0 < α) (hα1 : α < 1)
    (hi : Integrable (fun x => rootGradient α (p x) (D x)) μ)
    (hφ : AEStronglyMeasurable φ μ) (hdiv : AEStronglyMeasurable divφ μ)
    (C B : ℝ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hbφ : ∀ᵐ x ∂μ, |φ x| ≤ C) (hbdiv : ∀ᵐ x ∂μ, |divφ x| ≤ B)
    (ε : ℕ → ℝ) (hε0 : ∀ n, 0 < ε n) (hε1 : ∀ n, ε n ≤ 1)
    (hε : Tendsto ε atTop (𝓝 0))
    (hreg : ∀ n, (∫ x, regularizedRootGradient α (ε n) (p x) (D x)*φ x ∂μ) =
      -(∫ x, regularizedRoot α (ε n) (p x)*divφ x ∂μ)) :
    (∫ x, rootGradient α (p x) (D x)*φ x ∂μ) = -(∫ x, (p x)^α*divφ x ∂μ) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun x => regularizedRootGradient α (ε n) (p x) (D x)) μ :=
    (((hp.aemeasurable.add_const (ε n)).pow_const (α-1)).aestronglyMeasurable.const_mul α).mul hD
  have hgi (n : ℕ) : Integrable (fun x => regularizedRootGradient α (ε n) (p x) (D x)) μ := by
    apply hi.abs.mono' (hm n)
    filter_upwards [hp0,hzero] with x hx hz
    simpa only [Real.norm_eq_abs] using regularizedRootGradient_bound α (ε n) (p x) (D x)
      hα hα1 (hε0 n) hx hz
  have ht1 := l1_test_integral_tendsto _ _ φ C hgi hi hφ hC hbφ
    (regularizedRootGradient_L1 p D α hα hα1 hp.aestronglyMeasurable hD hp0 hzero hi ε hε0 hε)
  have ht2 := (l1_test_integral_tendsto _ _ divφ B
    (fun n => integrable_regularized_root p α (ε n) hp hp0 hα.le hα1.le (hε0 n) (hε1 n))
    (integrable_density_root p α hp hp0 hα.le hα1.le) hdiv hB hbdiv
    (regularizedRoot_L1 p α hp hp0 hα hα1.le ε hε0 hε1 hε)).neg
  have he : (fun n => ∫ x, regularizedRootGradient α (ε n) (p x) (D x)*φ x ∂μ) =
      (fun n => -(∫ x, regularizedRoot α (ε n) (p x)*divφ x ∂μ)) := funext hreg
  rw [he] at ht1
  exact tendsto_nhds_unique ht1 ht2
end
end LSV
