import LSV.ContinuousMartingaleMaximal
import LSV.ScalarMomentErrorBounds
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

theorem integral_norm_sub_le_L2_dist {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X Y : Ω → ℝ) (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, ‖X ω-Y ω‖ ∂μ)≤dist (hX.toLp X) (hY.toLp Y) := by
  have h := integral_abs_mul_le_sqrt μ (fun ω => X ω-Y ω) (fun _ => 1)
    (hX.sub hY) (memLp_const 1)
  simp only [abs_one,mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h
  rw [← realL2_toLp_dist_sq μ X Y hX hY,Real.sqrt_sq (dist_nonneg)] at h
  simpa only [Real.norm_eq_abs] using h

/-- Terminal L2 convergence of continuous martingales gives a subsequence
converging uniformly in time almost surely. The maximal estimate and the
summable exceptional sets are proved, not assumed. -/
theorem continuous_martingale_uniform_subsequence {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀ n, Martingale (X n) ℱ μ)
    (hX2 : ∀ n t, MemLp (X n t) 2 μ)
    (hc : ∀ n ω, Continuous (fun t => X n t ω))
    (tend : ι) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n)=tend)
    (happrox : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n≤N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (Y : Lp ℝ 2 μ)
    (hY : Tendsto (fun n => (hX2 n tend).toLp (X n tend)) atTop (𝓝 Y)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∀ᵐ ω ∂μ, ∃ g : C(ι,ℝ),
        Tendsto (fun n => (⟨fun t => X (σ n) t ω,hc (σ n) ω⟩ : C(ι,ℝ))) atTop (𝓝 g) := by
  obtain ⟨σ,hσ,hfast⟩ := Metric.exists_subseq_bounded_of_cauchySeq
    (fun n => (hX2 n tend).toLp (X n tend)) hY.cauchySeq (fun n => (1/4:ℝ)^n)
    (fun _ => by positivity)
  let bad := fun n => {ω | ∃ t, (1/2:ℝ)^n<‖X (σ (n+1)) t ω-X (σ n) t ω‖}
  have hbad (n : ℕ) : μ (bad n)≤ENNReal.ofReal ((1/2:ℝ)^n) := by
    have hmax := continuous_martingale_maximal μ ℱ
      (fun t ω => X (σ (n+1)) t ω-X (σ n) t ω)
      ((hX _).sub (hX _)) (fun ω => (hc _ ω).sub (hc _ ω))
      tend τ N hτ hend happrox ((1/2:ℝ)^n) (by positivity)
    apply hmax.trans (ENNReal.ofReal_le_ofReal ?_)
    have hnorm := integral_norm_sub_le_L2_dist μ _ _ (hX2 (σ (n+1)) tend) (hX2 (σ n) tend)
    have hdist := hfast n (σ (n+1)) (hσ.monotone (Nat.le_succ n))
    calc _ ≤ (1/4:ℝ)^n/(1/2:ℝ)^n :=
        div_le_div_of_nonneg_right (hnorm.trans hdist.le) (by positivity)
      _ = (1/2:ℝ)^n := by rw [← div_pow]; norm_num
  have hsum : (∑' n, μ (bad n))≠∞ :=
    (lt_of_le_of_lt (ENNReal.tsum_le_tsum hbad)
      ((summable_geometric_of_abs_lt_one (by norm_num : |(1/2:ℝ)|<1)).tsum_ofReal_lt_top)).ne
  refine ⟨σ,hσ,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  obtain ⟨k,hk⟩ := eventually_atTop.mp hω
  let f := fun n => (⟨fun t => X (σ n) t ω,hc (σ n) ω⟩ : C(ι,ℝ))
  have hstep (n : ℕ) : dist (f (n+k)) (f (n+1+k))≤(1/2:ℝ)^k*(1/2:ℝ)^n := by
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    have hnt := hk (n+k) (Nat.le_add_left k n)
    have ht : ‖X (σ (n+k+1)) t ω-X (σ (n+k)) t ω‖≤(1/2:ℝ)^(n+k) := by
      exact le_of_not_gt (fun h => hnt ⟨t,h⟩)
    simpa only [f,ContinuousMap.coe_mk,Real.dist_eq,Real.norm_eq_abs,
      abs_sub_comm,show n+1+k=n+k+1 by omega,pow_add,mul_comm] using ht
  have hC : CauchySeq f := (cauchySeq_shift k).mp
    (cauchySeq_of_le_geometric (1/2:ℝ) ((1/2:ℝ)^k) (by norm_num) hstep)
  exact cauchySeq_tendsto_of_complete hC

/-- A continuous version of the terminal-L2 martingale limit, adapted to
the original filtration. The pointwise `limUnder` construction preserves
adaptation, while a common uniform subsequence supplies path continuity. -/
theorem continuous_martingale_limit_of_terminal_L2_limit {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] [TopologicalSpace ι] [CompactSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀ n, Martingale (X n) ℱ μ)
    (hX2 : ∀ n t, MemLp (X n t) 2 μ)
    (hc : ∀ n ω, Continuous (fun t => X n t ω))
    (tend : ι) (htend : ∀ t, t≤tend) (τ : ℕ → ℕ → ι) (N : ℕ → ℕ)
    (hτ : ∀ n, Monotone (τ n)) (hend : ∀ n, τ n (N n)=tend)
    (happrox : ∀ t, ∃ k : ℕ → ℕ, (∀ n, k n≤N n) ∧
      Tendsto (fun n => τ n (k n)) atTop (𝓝 t))
    (Y : Lp ℝ 2 μ)
    (hY : Tendsto (fun n => (hX2 n tend).toLp (X n tend)) atTop (𝓝 Y)) :
    ∃ J : ι → Ω → ℝ, Martingale J ℱ μ ∧
      (∀ᵐ ω ∂μ, Continuous (fun t => J t ω)) ∧
      (∀ t, MemLp (J t) 2 μ) ∧
      (∀ t, Tendsto (fun n => ∫ ω, (X n t ω-J t ω)^2 ∂μ) atTop (𝓝 0)) := by
  let V := fun t => realL2ConditionalProjection (ℱ t) μ (ℱ.le t) Y
  have hlim (t : ι) : Tendsto (fun n => (hX2 n t).toLp (X n t)) atTop (𝓝 (V t)) := by
    have h := ((realL2ConditionalProjection (ℱ t) μ (ℱ.le t)).continuous.tendsto Y).comp hY
    have he (n : ℕ) := martingale_L2_projection_identity μ ℱ (X n) (hX n) (hX2 n) t tend (htend t)
    simpa only [Function.comp_def,he] using h
  obtain ⟨I,hI,hIae,hI2,herr⟩ := martingale_representative_of_L2_limit μ ℱ X hX hX2 V hlim
  obtain ⟨σ,hσ,huniform⟩ := continuous_martingale_uniform_subsequence μ ℱ X hX hX2 hc
    tend τ N hτ hend happrox Y hY
  let J := fun t ω => limUnder atTop (fun n => X (σ n) t ω)
  have hJadapt : StronglyAdapted ℱ J := by
    intro t
    letI : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder (fun n => (hX (σ n)).stronglyMeasurable t)
  have hJcont : ∀ᵐ ω ∂μ, Continuous (fun t => J t ω) := by
    filter_upwards [huniform] with ω hω
    obtain ⟨g,hg⟩ := hω
    have he : (fun t => J t ω)=g := by
      funext t
      exact (((continuous_eval_const t).tendsto g).comp hg).limUnder_eq
    rw [he]
    exact g.continuous
  have hJae (t : ι) : J t =ᵐ[μ] (V t : Ω → ℝ) := by
    obtain ⟨k,hk,hae⟩ := (tendstoInMeasure_of_tendsto_Lp ((hlim t).comp hσ.tendsto_atTop)).exists_seq_tendsto_ae
    have hrep (n : ℕ) : ((hX2 (σ (k n)) t).toLp (X (σ (k n)) t) : Ω → ℝ)=ᵐ[μ] X (σ (k n)) t :=
      (hX2 (σ (k n)) t).coeFn_toLp
    filter_upwards [huniform,hae,ae_all_iff.mpr hrep] with ω hω hv hr
    obtain ⟨g,hg⟩ := hω
    have ht := ((continuous_eval_const t).tendsto g).comp hg
    have he : J t ω=g t := ht.limUnder_eq
    have heq : (fun n => ((hX2 (σ (k n)) t).toLp (X (σ (k n)) t)) ω)=
        (fun n => X (σ (k n)) t ω) := funext hr
    change Tendsto (fun n => ((hX2 (σ (k n)) t).toLp (X (σ (k n)) t)) ω) atTop (𝓝 (V t ω)) at hv
    rw [heq] at hv
    exact he.trans (tendsto_nhds_unique (ht.comp hk.tendsto_atTop) hv)
  have heq (t : ι) : I t=ᵐ[μ] J t := (hIae t).trans (hJae t).symm
  refine ⟨J,hI.congr hJadapt heq,hJcont,fun t => (hI2 t).ae_eq (heq t),?_⟩
  intro t
  have hsame (n : ℕ) : (∫ ω, (X n t ω-J t ω)^2 ∂μ)=∫ ω, (X n t ω-I t ω)^2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [heq t] with ω hω
    rw [hω]
  simpa only [hsame] using herr t

end
end LSV
