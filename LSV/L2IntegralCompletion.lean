import LSV.ElementaryIntegralRefinement

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators RealInnerProductSpace
set_option autoImplicit false
namespace LSV
noncomputable section

theorem realL2_norm_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Lp ℝ 2 μ) :
    ‖f‖^2=∫ ω, (f ω)^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun ω => by change f ω*f ω=(f ω)^2; ring)

theorem realL2_dist_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Lp ℝ 2 μ) :
    dist f g ^2=∫ ω, (f ω-g ω)^2 ∂μ := by
  rw [dist_eq_norm,realL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f g] with ω hω
  rw [hω]
  rfl

theorem realL2_toLp_dist_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g)^2=∫ ω, (f ω-g ω)^2 ∂μ := by
  rw [realL2_dist_sq]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with ω hf hg
  rw [hf,hg]

/-- Completeness produces an actual L2 random variable from mean-square
Cauchy estimates. This lemma does not assume a limiting stochastic integral. -/
theorem exists_L2_limit_of_square_cauchy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ n, MemLp (X n) 2 μ)
    (hC : ∀ ε>0, ∃ N, ∀ m≥N, ∀ n≥N, (∫ ω, (X m ω-X n ω)^2 ∂μ)<ε) :
    ∃ Y : Lp ℝ 2 μ,
      Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 Y) ∧
      Tendsto (fun n => ∫ ω, (X n ω-Y ω)^2 ∂μ) atTop (𝓝 0) := by
  have hC' : CauchySeq (fun n => (hX n).toLp (X n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hC (ε^2) (sq_pos_of_pos hε)
    refine ⟨N,fun m hm n hn => ?_⟩
    have he := hN m hm n hn
    rw [← realL2_toLp_dist_sq μ _ _ (hX m) (hX n)] at he
    have hd := dist_nonneg (x:=(hX m).toLp (X m)) (y:=(hX n).toLp (X n))
    nlinarith
  obtain ⟨Y,hY⟩ := cauchySeq_tendsto_of_complete hC'
  refine ⟨Y,hY,?_⟩
  have he (n : ℕ) : (∫ ω, (X n ω-Y ω)^2 ∂μ)=dist ((hX n).toLp (X n)) Y^2 := by
    rw [realL2_dist_sq]
    apply integral_congr_ae
    filter_upwards [(hX n).coeFn_toLp] with ω hω
    rw [hω]
  simp_rw [he]
  simpa using (hY.dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => Y) atTop (𝓝 Y))).pow 2

/-- An L2 limit obtained by completion has the expected limiting energy. -/
theorem L2_limit_energy {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (hX : ∀ n, MemLp (X n) 2 μ)
    (Y : Lp ℝ 2 μ) (hY : Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 Y)) :
    Tendsto (fun n => ∫ ω, (X n ω)^2 ∂μ) atTop (𝓝 (∫ ω, (Y ω)^2 ∂μ)) := by
  have he (n : ℕ) : (∫ ω, (X n ω)^2 ∂μ)=‖(hX n).toLp (X n)‖^2 := by
    rw [realL2_norm_sq]
    apply integral_congr_ae
    filter_upwards [(hX n).coeFn_toLp] with ω hω
    rw [hω]
  simp_rw [he]
  rw [← realL2_norm_sq]
  exact hY.norm.pow 2

/-- Independence of approximation: vanishing cross-errors force identical
L2 limits, even if the two sequences were built on different grids. -/
theorem L2_limit_unique_of_cross_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : ℕ → Ω → ℝ)
    (hX : ∀ n, MemLp (X n) 2 μ) (hY : ∀ n, MemLp (Y n) 2 μ)
    (U V : Lp ℝ 2 μ)
    (hU : Tendsto (fun n => (hX n).toLp (X n)) atTop (𝓝 U))
    (hV : Tendsto (fun n => (hY n).toLp (Y n)) atTop (𝓝 V))
    (herr : Tendsto (fun n => ∫ ω, (X n ω-Y n ω)^2 ∂μ) atTop (𝓝 0)) : U=V := by
  have he : Tendsto (fun n => ∫ ω, (X n ω-Y n ω)^2 ∂μ) atTop (𝓝 (dist U V^2)) := by
    simp_rw [← realL2_toLp_dist_sq μ _ _ (hX _) (hY _)]
    exact (hU.dist hV).pow 2
  have hz := tendsto_nhds_unique he herr
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x:=U) (y:=V)]

end
end LSV
