import LSV.DoobL2Finite
import Mathlib.Topology.ContinuousMap.Compact

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite grid maxima converge to the supremum norm of the same
continuous path. The grids need not be nested. -/
theorem continuousPath_grid_max_tendsto {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] [Nonempty ι]
    (f : C(ι,ℝ)) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Tendsto (fun n => nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) ())
      atTop (𝓝 ‖f‖) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty)
    f.continuous.norm.continuousOn
  have he : ‖f t‖=‖f‖ := le_antisymm (f.norm_coe_le_norm t)
    ((f.norm_le (norm_nonneg _)).mpr (fun s => ht (Set.mem_univ s)))
  obtain ⟨k,hk,hlim⟩ := ha t
  have hlo (n) : ‖f (τ n (k n))‖≤
      nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) () :=
    le_nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖)
      (N n+1) (k n) (by have := hk n; omega) ()
  have hhi (n) : nonnegativeRunningMax (fun k (_ : Unit) => ‖f (τ n k)‖) (N n+1) ()≤‖f‖ :=
    nonnegativeRunningMax_le _ _ _ _ (norm_nonneg _) (fun k _ => f.norm_coe_le_norm _)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le _ tendsto_const_nhds hlo hhi
  simpa only [he,Function.comp_def] using (f.continuous.norm.tendsto t).comp hlim

/-- Fatou transfers a nonnegative integral bound through pointwise a.e.
convergence. Integrability of the limit is a conclusion. -/
theorem nonnegative_integral_budget_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) (C : ℝ) (hC : 0≤C)
    (hi : ∀ n,Integrable (f n) μ) (hn : ∀ n ω,0≤f n ω)
    (hb : ∀ n,(∫ ω,f n ω ∂μ)≤C)
    (hgm : AEStronglyMeasurable g μ) (hg0 : ∀ ω,0≤g ω)
    (hl : ∀ᵐ ω ∂μ,Tendsto (fun n => f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ (∫ ω,g ω ∂μ)≤C := by
  have he : (∫⁻ ω,ENNReal.ofReal (g ω) ∂μ)≤ENNReal.ofReal C := by
    have ht := hl.mono (fun ω h => ENNReal.continuous_ofReal.continuousAt.tendsto.comp h)
    calc
      _ = ∫⁻ ω,liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂μ :=
        lintegral_congr_ae (ht.mono (fun _ h => h.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ ω,ENNReal.ofReal (f n ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hi n).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hn n))]
        exact ENNReal.ofReal_le_ofReal (hb n)
  have hgi : Integrable g μ := by
    refine ⟨hgm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_of_nonneg (hg0 _)] using he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

/-- Doob's L2 inequality for a measurable continuous-path martingale.
The supremum is its actual path norm, and its square integrability is proved
from coordinate L2 moments, rather than assumed. -/
theorem continuous_martingale_square_maximal {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ) (hX2 : ∀ t,MemLp (fun ω => X ω t) 2 μ)
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n,Monotone (τ n)) (hend : ∀ n,τ n (N n)=tend)
    (ha : ∀ t,∃ k : ℕ → ℕ,(∀ n,k n≤N n) ∧ Tendsto (fun n => τ n (k n)) atTop (𝓝 t)) :
    Integrable (fun ω => ‖X ω‖^2) μ ∧
      (∫ ω,‖X ω‖^2 ∂μ)≤4*(∫ ω,(X ω tend)^2 ∂μ) := by
  let G := fun n => nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) (N n+1)
  have hGi (n) : MemLp (G n) 2 μ := by
    let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace Ω) :=
      ⟨fun k => ℱ (τ n k),fun i j hij => ℱ.mono (hτ n hij),fun k => ℱ.le (τ n k)⟩
    exact nonnegativeRunningMax_memLp_two μ 𝒢 _ (fun k => (hX.stronglyMeasurable _).norm)
      (fun k => (hX2 _).norm) (N n+1)
  have hGb (n) : (∫ ω,(G n ω)^2 ∂μ)≤4*(∫ ω,(X ω tend)^2 ∂μ) := by
    simpa only [hend] using martingale_grid_square_maximal μ ℱ _ hX hX2 (τ n) (hτ n) (N n)
  apply nonnegative_integral_budget_of_ae_tendsto μ (fun n ω => (G n ω)^2)
    (fun ω => ‖X ω‖^2) _ (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
    (fun n => (hGi n).integrable_sq) (fun _ _ => sq_nonneg _) hGb
    (hXm.norm.pow_const 2).aestronglyMeasurable (fun _ => sq_nonneg _)
  apply ae_of_all
  intro ω
  have he (n k) : nonnegativeRunningMax (fun k (_ : Unit) => ‖X ω (τ n k)‖) k ()=
      nonnegativeRunningMax (fun k ω => ‖X ω (τ n k)‖) k ω := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [nonnegativeRunningMax,ih]
  simpa only [he] using (continuousPath_grid_max_tendsto (X ω) τ N ha).pow 2

/-- A small terminal square budget controls the entire continuous path in
probability. This is the residual estimate needed after truncating the
characteristics; no moment of the initial spatial coordinate occurs. -/
theorem continuous_martingale_maximal_probability
    {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι] [Nonempty ι]
    [MeasurableSpace C(ι,ℝ)] [BorelSpace C(ι,ℝ)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : Ω → C(ι,ℝ)) (hXm : Measurable X)
    (hX : Martingale (fun t ω => X ω t) ℱ μ)
    (hX2 : ∀ t, MemLp (fun ω => X ω t) 2 μ)
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n)=tend)
    (ha : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n≤N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (ε : ℝ) (hε : 0 < ε) :
    ε^2 * μ.real {ω | ε ≤ ‖X ω‖} ≤
      4 * (∫ ω, (X ω tend)^2 ∂μ) := by
  obtain ⟨hi, hb⟩ := continuous_martingale_square_maximal μ ℱ X hXm
    hX hX2 tend τ N hτ hend ha
  have hm := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun ω => sq_nonneg ‖X ω‖)) hi (ε^2)
  have he : {ω | ε^2 ≤ ‖X ω‖^2} = {ω | ε ≤ ‖X ω‖} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      nlinarith [norm_nonneg (X ω)]
    · intro h
      exact pow_le_pow_left₀ hε.le h 2
  rw [he] at hm
  exact hm.trans hb

end
end LSV
