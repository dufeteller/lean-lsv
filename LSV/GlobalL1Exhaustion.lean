import LSV.WeightedProducts

open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The tail of a fixed integrable function outside coercive sublevels tends
to zero. The only fact used about W is that it is a finite real-valued function. -/
theorem integrable_sublevel_tail_tendsto (g W : Ω → ℝ)
    (hg : Integrable g μ) (hW : Measurable W) :
    Tendsto (fun N : ℕ => ∫ x in {x | (N:ℝ)+1 < W x}, g x ∂μ) atTop (𝓝 0) := by
  let A := fun N : ℕ => {x | (N:ℝ)+1 < W x}
  have hA (N : ℕ) : MeasurableSet (A N) := measurableSet_lt measurable_const hW
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ : Ω => (0:ℝ)) (fun x => |g x|)
    (fun N => (hg.aestronglyMeasurable.indicator (hA N))) hg.abs
    (fun N => Eventually.of_forall (fun x => by
      simp only [Real.norm_eq_abs]
      by_cases hx : x ∈ A N
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]; simpa only [abs_zero] using abs_nonneg (g x)))
    (Eventually.of_forall (fun x => by
      obtain ⟨N,hN⟩ := exists_nat_gt (W x)
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      have hnn : (N:ℝ) ≤ n := by exact_mod_cast hn
      have hx : x ∉ A n := by dsimp [A]; simp only [mem_setOf_eq,not_lt]; linarith
      simp only [Set.indicator_of_notMem hx]))
  have he (N : ℕ) : (∫ x, (A N).indicator g x ∂μ) = ∫ x in A N, g x ∂μ := integral_indicator (hA N)
  simpa only [he,integral_zero] using ht

/-- Local-to-global convergence from uniform integrable tails. The limit-tail
estimate is proved by Fatou, not supplied as an additional assumption. -/
theorem global_L1_of_local_tails (fn : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (A : ℕ → Set Ω) (τ : ℕ → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hA : ∀ N, MeasurableSet (A N))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (htail : ∀ N n, (∫ x in (A N)ᶜ, |fn n x| ∂μ) ≤ τ N)
    (hτ : Tendsto τ atTop (𝓝 0))
    (hlocal : ∀ N, Tendsto (fun n => ∫ x in A N, |fn n x-f x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0) := by
  have hlimtail (N : ℕ) : (∫ x in (A N)ᶜ, |f x| ∂μ) ≤ τ N := by
    exact (nonnegative_fatou_bound (μ := μ.restrict (A N)ᶜ)
      (fun n x => |fn n x|) (fun x => |f x|) (τ N)
      (fun n => (hfn n).abs.restrict) hf.abs.aestronglyMeasurable.restrict
      (fun n => Eventually.of_forall (fun x => abs_nonneg _))
      (Eventually.of_forall (fun x => abs_nonneg _)) (htail N)
      ((ht.filter_mono ae_restrict_le).mono (fun x hx => hx.abs))).2
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hτ (ε/4) (by linarith)
  have hτsmall : τ N < ε/4 := by
    have hh := hN N le_rfl
    simp only [Real.dist_eq,sub_zero] at hh
    exact (le_abs_self _).trans_lt hh
  obtain ⟨n₀,hn₀⟩ := Metric.tendsto_atTop.mp (hlocal N) (ε/2) (by linarith)
  refine ⟨n₀,?_⟩
  intro n hn
  have htaildiff : (∫ x in (A N)ᶜ, |fn n x-f x| ∂μ) ≤ 2*τ N := by
    have h₁ : Integrable (fun x => |fn n x|) (μ.restrict (A N)ᶜ) := (hfn n).abs.restrict
    have h₂ : Integrable (fun x => |f x|) (μ.restrict (A N)ᶜ) := hf.abs.restrict
    have hsum : Integrable (fun x => |fn n x|+|f x|) (μ.restrict (A N)ᶜ) := h₁.add h₂
    have hh := integral_mono ((hfn n).sub hf).abs.restrict hsum (fun x => abs_sub (fn n x) (f x))
    rw [integral_add h₁ h₂] at hh
    simp only [Pi.sub_apply] at hh
    linarith [htail N n,hlimtail N]
  have he := integral_add_compl (hA N) ((hfn n).sub hf).abs
  simp only [Pi.sub_apply] at he
  have hsmall := hn₀ n hn
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))] at hsmall ⊢
  linarith


/-- Equivalent epsilon-tail form, convenient when the positive entropy
estimate is ε C_m + K_ε C_4/R. The limit tail is still derived by Fatou. -/
theorem global_L1_of_local_tight (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) (A : ℕ → Set Ω)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hA : ∀ N, MeasurableSet (A N))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x)))
    (htight : ∀ ε > 0, ∃ N, ∀ n, (∫ x in (A N)ᶜ, |fn n x| ∂μ) ≤ ε)
    (hlocal : ∀ N, Tendsto (fun n => ∫ x in A N, |fn n x-f x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := htight (ε/4) (by linarith)
  have hlimtail : (∫ x in (A N)ᶜ, |f x| ∂μ) ≤ ε/4 :=
    (nonnegative_fatou_bound (μ := μ.restrict (A N)ᶜ)
      (fun n x => |fn n x|) (fun x => |f x|) (ε/4)
      (fun n => (hfn n).abs.restrict) hf.abs.aestronglyMeasurable.restrict
      (fun n => Eventually.of_forall (fun x => abs_nonneg _))
      (Eventually.of_forall (fun x => abs_nonneg _)) hN
      ((ht.filter_mono ae_restrict_le).mono (fun x hx => hx.abs))).2
  obtain ⟨n₀,hn₀⟩ := Metric.tendsto_atTop.mp (hlocal N) (ε/3) (by linarith)
  refine ⟨n₀,?_⟩
  intro n hn
  have h₁ : Integrable (fun x => |fn n x|) (μ.restrict (A N)ᶜ) := (hfn n).abs.restrict
  have h₂ : Integrable (fun x => |f x|) (μ.restrict (A N)ᶜ) := hf.abs.restrict
  have hsum : Integrable (fun x => |fn n x|+|f x|) (μ.restrict (A N)ᶜ) := h₁.add h₂
  have hh := integral_mono ((hfn n).sub hf).abs.restrict hsum (fun x => abs_sub (fn n x) (f x))
  rw [integral_add h₁ h₂] at hh
  have he := integral_add_compl (hA N) ((hfn n).sub hf).abs
  simp only [Pi.sub_apply] at hh he
  have hsmall := hn₀ n hn
  simp only [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun x => abs_nonneg _))] at hsmall ⊢
  linarith [hN n]


/-- Strong L¹ is stable under subtraction, including signed entropy parts. -/
theorem subtraction_L1_tendsto (fn gn : ℕ → Ω → ℝ) (f g : Ω → ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hgn : ∀ n, Integrable (gn n) μ)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hft : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0))
    (hgt : Tendsto (fun n => ∫ x, |gn n x-g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |(fn n x-gn n x)-(f x-g x)| ∂μ) atTop (𝓝 0) := by
  have hb (n : ℕ) : (∫ x, |(fn n x-gn n x)-(f x-g x)| ∂μ) ≤
      (∫ x, |fn n x-f x| ∂μ)+(∫ x, |gn n x-g x| ∂μ) := by
    have h₁ : Integrable (fun x => |fn n x-f x|) μ := ((hfn n).sub hf).abs
    have h₂ : Integrable (fun x => |gn n x-g x|) μ := ((hgn n).sub hg).abs
    have hl : Integrable (fun x => |(fn n x-gn n x)-(f x-g x)|) μ :=
      (((hfn n).sub (hgn n)).sub (hf.sub hg)).abs
    rw [← integral_add h₁ h₂]
    apply integral_mono hl (h₁.add h₂)
    intro x
    simp only [Pi.add_apply]
    have he : fn n x-gn n x-(f x-g x) = (fn n x-f x)-(gn n x-g x) := by ring
    rw [he]
    exact abs_sub _ _
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hb (by simpa using hft.add hgt)

end
end LSV
