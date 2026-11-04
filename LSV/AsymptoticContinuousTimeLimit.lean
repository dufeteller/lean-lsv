import LSV.IntervalUniformCauchy

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Construction of a continuous representative from uniform Cauchy and an
ASYMPTOTIC pointwise modulus. The approximants need not be continuous. -/
theorem exists_continuous_time_limit (T : ℝ) (f : ℕ → ℝ → ℝ)
    (hC : UniformCauchySeqOn f atTop (Icc 0 T))
    (hmod : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ u v : ℝ, u ∈ Icc 0 T → v ∈ Icc 0 T → |v-u| ≤ δ → |f n v-f n u| ≤ ε) :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 T) ∧ TendstoUniformlyOn f F atTop (Icc 0 T) := by
  classical
  have hp (x : ℝ) : ∃ a : ℝ, x ∈ Icc 0 T → Tendsto (fun n => f n x) atTop (𝓝 a) := by
    by_cases hx : x ∈ Icc 0 T
    · obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (hC.cauchySeq hx)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => False.elim (hx h)⟩
  choose F hF using hp
  have hU := hC.tendstoUniformlyOn_of_tendsto hF
  refine ⟨F,?_,hU⟩
  apply Metric.continuousOn_iff.mpr
  intro x hx ε hε
  obtain ⟨δ,hδ,hm⟩ := hmod (ε/4) (by positivity)
  have hu := (Metric.tendstoUniformlyOn_iff.mp hU) (ε/4) (by positivity)
  obtain ⟨n,hn,hu⟩ := (hm.and hu).exists
  refine ⟨δ,hδ,?_⟩
  intro y hy hxy
  have hb := hn x y hx hy (by simpa only [Real.dist_eq] using hxy.le)
  have hux := hu x hx
  have huy := hu y hy
  simp only [Real.dist_eq] at hux huy ⊢
  have h1 := abs_sub_le (F y) (f n y) (F x)
  have h2 := abs_sub_le (f n y) (f n x) (F x)
  rw [abs_sub_comm (f n x) (F x)] at h2
  linarith

theorem compactTime_integral_const (T c : ℝ) (hT : 0 ≤ T) :
    (∫ _t, c ∂compactTimeMeasure T)=T*c := by
  change (∫ _t in Icc (0:ℝ) T, c)=_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT,intervalIntegral.integral_const]
  simp only [sub_zero,smul_eq_mul]

/-- On the actual finite interval, the constructed continuous uniform limit
is also the strong L1 limit. All integrability conclusions are included. -/
theorem uniform_time_limit_L1 (T : ℝ) (hT : 0 < T) (f : ℕ → ℝ → ℝ) (F : ℝ → ℝ)
    (hf : ∀ n, Integrable (f n) (compactTimeMeasure T))
    (hF : ContinuousOn F (Icc 0 T)) (hu : TendstoUniformlyOn f F atTop (Icc 0 T)) :
    Integrable F (compactTimeMeasure T) ∧
      Tendsto (fun n => ∫ t, |f n t-F t| ∂compactTimeMeasure T) atTop (𝓝 0) := by
  have hiF : Integrable F (compactTimeMeasure T) := hF.integrableOn_compact isCompact_Icc
  refine ⟨hiF,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
  · intro b hb
    let η := b/(2*(T+1))
    have hη : 0 < η := div_pos hb (by linarith)
    have hηEq : η*(2*(T+1))=b := div_mul_cancel₀ b (by linarith)
    have hsmall : T*η < b := by nlinarith
    have hh := (Metric.tendstoUniformlyOn_iff.mp hu) η hη
    filter_upwards [hh] with n hn
    have hi : Integrable (fun t => |f n t-F t|) (compactTimeMeasure T) := ((hf n).sub hiF).abs
    have hm := integral_mono_ae hi (integrable_const η) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hval := (hn t ht).le
      simpa only [Real.dist_eq,abs_sub_comm] using hval)
    rw [compactTime_integral_const T η hT.le] at hm
    exact hm.trans_lt hsmall

/-- A strong L1 limit and a constructed continuous uniform limit represent
the SAME time function almost everywhere; no new limiting object is substituted. -/
theorem time_L1_limit_unique (T : ℝ) (f : ℕ → ℝ → ℝ) (F G : ℝ → ℝ)
    (hf : ∀ n, Integrable (f n) (compactTimeMeasure T))
    (hF : Integrable F (compactTimeMeasure T)) (hG : Integrable G (compactTimeMeasure T))
    (hlimF : Tendsto (fun n => ∫ t, |f n t-F t| ∂compactTimeMeasure T) atTop (𝓝 0))
    (hlimG : Tendsto (fun n => ∫ t, |f n t-G t| ∂compactTimeMeasure T) atTop (𝓝 0)) :
    F =ᵐ[compactTimeMeasure T] G := by
  have hb n : (∫ t, |F t-G t| ∂compactTimeMeasure T) ≤
      (∫ t, |f n t-F t| ∂compactTimeMeasure T)+(∫ t, |f n t-G t| ∂compactTimeMeasure T) := by
    have hi1 : Integrable (fun t => |f n t-F t|) (compactTimeMeasure T) := ((hf n).sub hF).abs
    have hi2 : Integrable (fun t => |f n t-G t|) (compactTimeMeasure T) := ((hf n).sub hG).abs
    rw [← integral_add hi1 hi2]
    apply integral_mono ((hF.sub hG).abs) (((hf n).sub hF).abs.add ((hf n).sub hG).abs)
    intro t
    have hh := abs_sub_le (F t) (f n t) (G t)
    rwa [abs_sub_comm (F t) (f n t)] at hh
  have hz : (∫ t, |F t-G t| ∂compactTimeMeasure T)=0 := by
    have hh := le_of_tendsto_of_tendsto tendsto_const_nhds (hlimF.add hlimG)
      (Filter.Eventually.of_forall hb)
    have hp : 0 ≤ (∫ t, |F t-G t| ∂compactTimeMeasure T) := integral_nonneg (fun t => abs_nonneg (F t-G t))
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all (compactTimeMeasure T) (fun t => abs_nonneg (F t-G t))) ((hF.sub hG).abs)).mp hz
  filter_upwards [hzero] with t ht
  exact sub_eq_zero.mp (abs_eq_zero.mp ht)
end
end LSV
