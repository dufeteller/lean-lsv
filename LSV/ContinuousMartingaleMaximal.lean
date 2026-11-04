import LSV.L2MartingaleLimit
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Measure.Continuity

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem martingale_norm_submartingale {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) :
    Submartingale (fun t ω => ‖X t ω‖) ℱ μ := by
  refine ⟨fun t => (hX.stronglyMeasurable t).norm, ?_, fun t => (hX.integrable t).norm⟩
  intro s t hst
  filter_upwards [norm_condExp_le (m:=ℱ s) (μ:=μ) (X t), hX.condExp_ae_eq hst] with ω hle heq
  simpa only [heq] using hle

/-- Weak maximal estimate on any ordered deterministic grid, with the
terminal expectation rather than an assumed maximal moment. -/
theorem martingale_grid_maximal {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ)
    (τ : ℕ → ι) (hτ : Monotone τ) (N : ℕ) (ε : ℝ) (hε : 0<ε) :
    μ {ω | ∃ k≤N, ε≤‖X (τ k) ω‖} ≤
      ENNReal.ofReal ((∫ ω, ‖X (τ N) ω‖ ∂μ)/ε) := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
    ⟨fun k => ℱ (τ k), fun i j hij => ℱ.mono (hτ hij), fun k => ℱ.le (τ k)⟩
  have hM : Martingale (fun k => X (τ k)) 𝒢 μ :=
    ⟨fun k => hX.stronglyMeasurable (τ k), fun i j hij => hX.condExp_ae_eq (hτ hij)⟩
  have hsub := martingale_norm_submartingale μ 𝒢 _ hM
  have hm := maximal_ineq hsub (fun k ω => norm_nonneg _) (ε:=ε.toNNReal) N
  simp only [Real.coe_toNNReal ε hε.le] at hm
  have he : {ω | ε≤(Finset.range (N+1)).sup' Finset.nonempty_range_add_one
      (fun k => ‖X (τ k) ω‖)}={ω | ∃ k≤N, ε≤‖X (τ k) ω‖} := by
    ext ω
    simp only [mem_ofPred_eq,Finset.le_sup'_iff,Finset.mem_range]
    constructor <;> rintro ⟨k,hk,h⟩ <;> exact ⟨k,by omega,h⟩
  rw [he] at hm
  have hi := setIntegral_le_integral (hX.integrable (τ N)).norm
    (ae_of_all _ (fun ω => norm_nonneg (X (τ N) ω)))
      (s:={ω | ∃ k≤N, ε≤‖X (τ k) ω‖})
  have hbound := hm.trans (ENNReal.ofReal_le_ofReal hi)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => norm_nonneg _))] at hr
  rw [Real.coe_toNNReal ε hε.le] at hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ {ω | ∃ k≤N, ε≤‖X (τ k) ω‖})]
  apply ENNReal.ofReal_le_ofReal
  exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hr)

/-- Uniform bounds on event measures also bound their eventual occurrence.
No measurability assumption is needed for this outer-measure estimate. -/
theorem measure_eventually_mem_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : ℕ → Set Ω) (C : ℝ≥0∞) (h : ∀ n, μ (s n)≤C) :
    μ {ω | ∀ᶠ n in atTop, ω∈s n}≤C := by
  let A := fun N : ℕ => {ω | ∀ n≥N, ω∈s n}
  have hA : Monotone A := by
    intro i j hij ω hω n hn
    exact hω n (hij.trans hn)
  have he : {ω | ∀ᶠ n in atTop, ω∈s n}=⋃ N, A N := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,A,eventually_atTop]
  rw [he,hA.measure_iUnion]
  apply iSup_le
  intro N
  exact (measure_mono (fun ω (hω : ω∈A N) => hω N le_rfl)).trans (h N)

/-- Weak maximal inequality for a continuous martingale. Finite ordered
grids approximate every time; no continuous-time optional stopping or
maximal-integrability theorem is postulated. -/
theorem continuous_martingale_maximal {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ)
    (hc : ∀ ω, Continuous (fun t => X t ω))
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n)=tend)
    (happrox : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n≤N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (ε : ℝ) (hε : 0<ε) :
    μ {ω | ∃ t, ε<‖X t ω‖}≤ENNReal.ofReal ((∫ ω, ‖X tend ω‖ ∂μ)/ε) := by
  let s := fun n => {ω | ∃ k≤N n, ε≤‖X (τ n k) ω‖}
  have hs (n : ℕ) : μ (s n)≤ENNReal.ofReal ((∫ ω, ‖X tend ω‖ ∂μ)/ε) := by
    simpa only [hend] using martingale_grid_maximal μ ℱ X hX (τ n) (hτ n) (N n) ε hε
  apply (measure_mono (s:={ω | ∃ t, ε<‖X t ω‖})
    (t:={ω | ∀ᶠ n in atTop, ω∈s n}) ?_).trans
      (measure_eventually_mem_le μ s _ hs)
  rintro ω ⟨t,ht⟩
  obtain ⟨k,hk,htend⟩ := happrox t
  have hlim := ((hc ω).norm.tendsto t).comp htend
  filter_upwards [hlim.eventually (Ioi_mem_nhds ht)] with n hn
  exact ⟨k n,hk n,hn.le⟩

end
end LSV
