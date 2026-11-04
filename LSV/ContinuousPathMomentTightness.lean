import LSV.ContinuousPathGridCompactness
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem measure_abs_gt_of_fourth_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) (hX : Measurable X) (B R : ℝ) (hR : 0<R)
    (hb : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal B) :
    μ {z | R< |X z| }≤ENNReal.ofReal (B/R^4) := by
  have hsub : {z | R< |X z| }⊆{z | ENNReal.ofReal (R^4)≤ENNReal.ofReal ((X z)^4)} := by
    intro z hz
    apply ENNReal.ofReal_le_ofReal
    have hp := pow_le_pow_left₀ hR.le (le_of_lt hz) 4
    simpa only [← abs_pow,abs_of_nonneg (show 0≤(X z)^4 by positivity)] using hp
  have he := meas_ge_le_lintegral_div (μ:=μ) (hX.pow_const 4).ennreal_ofReal.aemeasurable
    (show ENNReal.ofReal (R^4)≠0 by positivity) ENNReal.ofReal_ne_top
  apply (measure_mono hsub).trans (he.trans _)
  calc (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)/ENNReal.ofReal (R^4)
      ≤ENNReal.ofReal B/ENNReal.ofReal (R^4) := by
        simp only [div_eq_mul_inv]
        exact mul_le_mul' hb le_rfl
    _ = ENNReal.ofReal (B/R^4) := (ENNReal.ofReal_div_of_pos (pow_pos hR 4)).symm

def scalarGridBadSet (M : ℝ) (n : ℕ) : Set C(ScalarUnitTime,ℝ) :=
  ⋃ k∈Finset.range (32^n),{f | M*(1/2:ℝ)^n<dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n (k+1)))}

theorem scalarGridBadSet_bound (μ : ProbabilityMeasure C(ScalarUnitTime,ℝ))
    (C M : ℝ) (hC : 0≤C) (hM : 0<M)
    (hm : ∀ s t : ScalarUnitTime,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(μ:Measure C(ScalarUnitTime,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2))
    (n : ℕ) : (μ:Measure C(ScalarUnitTime,ℝ)) (scalarGridBadSet M n)≤ENNReal.ofReal (C/M^4*(1/2:ℝ)^n) := by
  have hb (k : ℕ) (hk : k∈Finset.range (32^n)) :
      (μ:Measure C(ScalarUnitTime,ℝ)) {f | M*(1/2:ℝ)^n<dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n (k+1)))}≤
        ENNReal.ofReal (C/((32:ℝ)^n)^2/(M*(1/2:ℝ)^n)^4) := by
    have hk' := Finset.mem_range.mp hk
    have he := measure_abs_gt_of_fourth_bound (μ:Measure C(ScalarUnitTime,ℝ)) (fun f=>f (scalarUnitGrid n (k+1))-f (scalarUnitGrid n k))
      (by fun_prop) (C*((scalarUnitGrid n (k+1):ℝ)-(scalarUnitGrid n k:ℝ))^2)
      (M*(1/2:ℝ)^n) (by positivity) (hm _ _)
    rw [scalarUnitGrid_val n (k+1) hk',scalarUnitGrid_val n k (Nat.le_of_lt hk')] at he
    convert he using 1
    · congr 1; ext f; simp only [mem_ofPred_eq,Real.dist_eq]; rw [abs_sub_comm]
    · congr 1
      simp only [Nat.cast_add,Nat.cast_one]
      field_simp
      ring
  calc (μ:Measure C(ScalarUnitTime,ℝ)) (scalarGridBadSet M n)
      ≤∑ k∈Finset.range (32^n),(μ:Measure C(ScalarUnitTime,ℝ)) {f | M*(1/2:ℝ)^n<dist
        (f (scalarUnitGrid n k)) (f (scalarUnitGrid n (k+1)))} := measure_biUnion_finset_le _ _
    _ ≤∑ _k∈Finset.range (32^n),ENNReal.ofReal (C/((32:ℝ)^n)^2/(M*(1/2:ℝ)^n)^4) :=
      Finset.sum_le_sum hb
    _ = ENNReal.ofReal (C/M^4*(1/2:ℝ)^n) := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity : 0≤((32^n:ℕ):ℝ))]
      congr 1
      simp only [Nat.cast_pow,Nat.cast_ofNat,mul_pow,div_pow,one_pow]
      have hbpow : (32:ℝ)^n=((2:ℝ)^n)^5 := by
        rw [← pow_mul,Nat.mul_comm n 5,pow_mul]
        norm_num
      rw [hbpow]
      generalize he : (2:ℝ)^n=b
      have hb0 : b≠0 := by rw [← he]; positivity
      field_simp

theorem scalarGridBadUnion_bound (μ : ProbabilityMeasure C(ScalarUnitTime,ℝ))
    (C M : ℝ) (hC : 0≤C) (hM : 0<M)
    (hm : ∀ s t : ScalarUnitTime,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(μ:Measure C(ScalarUnitTime,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2)) :
    (μ:Measure C(ScalarUnitTime,ℝ)) (⋃ n,scalarGridBadSet M n)≤ENNReal.ofReal (2*C/M^4) := by
  calc (μ:Measure C(ScalarUnitTime,ℝ)) (⋃ n,scalarGridBadSet M n)
      ≤∑' n,(μ:Measure C(ScalarUnitTime,ℝ)) (scalarGridBadSet M n) := measure_iUnion_le _
    _ ≤∑' n,ENNReal.ofReal (C/M^4*(1/2:ℝ)^n) :=
      ENNReal.tsum_le_tsum (fun n=>scalarGridBadSet_bound μ C M hC hM hm n)
    _ = ENNReal.ofReal (2*C/M^4) := by
      have hs := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_left (C/M^4)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hs.summable,hs.tsum_eq]
      congr 1
      ring

theorem scalarGridCompactSet_compl_bound (μ : ProbabilityMeasure C(ScalarUnitTime,ℝ))
    (C M R : ℝ) (hC : 0≤C) (hM : 0<M)
    (hm : ∀ s t : ScalarUnitTime,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(μ:Measure C(ScalarUnitTime,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2)) :
    (μ:Measure C(ScalarUnitTime,ℝ)) (scalarGridCompactSet M R)ᶜ≤
      (μ:Measure C(ScalarUnitTime,ℝ)) {f | R< |f ⟨0,by norm_num⟩| }+ENNReal.ofReal (2*C/M^4) := by
  have he : (scalarGridCompactSet M R)ᶜ=
      {f | R< |f ⟨0,by norm_num⟩| } ∪ ⋃ n,scalarGridBadSet M n := by
    ext f
    simp [scalarGridCompactSet,ScalarGridControl,scalarGridBadSet]
    simp only [← not_le,imp_iff_not_or]
  rw [he]
  exact (measure_union_le _ _).trans (add_le_add le_rfl (scalarGridBadUnion_bound μ C M hC hM hm))

/-- A proved tightness criterion on continuous paths. Only a common initial law
and a fourth-increment bound are needed; no moment of that initial law is assumed. -/
theorem continuousPath_isTight_of_fourth_moment {ι : Type*}
    (μ : ι → ProbabilityMeasure C(ScalarUnitTime,ℝ)) (μ₀ : ProbabilityMeasure ℝ)
    (C : ℝ) (hC : 0≤C)
    (hinit : ∀ i,(μ i).map (fun f=>f ⟨0,by norm_num⟩)=μ₀)
    (hm : ∀ i,∀ s t : ScalarUnitTime,
      (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(μ i:Measure C(ScalarUnitTime,ℝ)))≤ENNReal.ofReal (C*(t.1-s.1)^2)) :
    IsTightMeasureSet (range (fun i=>(μ i:Measure C(ScalarUnitTime,ℝ)))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε=⊤
  · exact ⟨∅,isCompact_empty,fun _ _=>htop ▸ le_top⟩
  have he : 0<ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have hl : Tendsto (fun R : ℝ=>(μ₀:Measure ℝ) {x | R< |x| }) atTop (𝓝 0) := by
    simpa only [iSup_singleton,Real.norm_eq_abs] using
      (tendsto_measure_norm_gt_of_isTightMeasureSet (S:= {(μ₀:Measure ℝ)})
        isTightMeasureSet_singleton)
  obtain ⟨R,hR⟩ := (hl.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<ENNReal.ofReal (ε.toReal/2) by positivity))).exists
  let M := 1+4*C/ε.toReal
  have hM1 : 1≤M := by
    dsimp [M]
    have : 0≤4*C/ε.toReal := by positivity
    linarith
  have hM : 0<M := lt_of_lt_of_le (by norm_num) hM1
  have hM4 : M≤M^4 := by nlinarith [sq_nonneg (M^2-1)]
  have hbudget : 2*C/M^4≤ε.toReal/2 := by
    apply (div_le_iff₀ (pow_pos hM 4)).mpr
    have heq : ε.toReal*M=ε.toReal+4*C := by dsimp [M]; field_simp
    nlinarith [mul_le_mul_of_nonneg_left hM4 he.le]
  refine ⟨scalarGridCompactSet M R,scalarGridCompactSet_isCompact M R hM.le,?_⟩
  rintro _ ⟨i,rfl⟩
  have hi : (μ i:Measure C(ScalarUnitTime,ℝ)) {f | R< |f ⟨0,by norm_num⟩| }=(μ₀:Measure ℝ) {x | R< |x| } := by
    have he := congrArg (fun ν : ProbabilityMeasure ℝ=>(ν:Measure ℝ) {x | R< |x| }) (hinit i)
    change ((μ i:Measure C(ScalarUnitTime,ℝ)).map (fun f=>f ⟨0,by norm_num⟩))
      {x | R < |x| }=(μ₀:Measure ℝ) {x | R < |x| } at he
    rw [Measure.map_apply (ContinuousMap.measurable_eval _)
      (measurableSet_lt measurable_const continuous_abs.measurable)] at he
    exact he

  calc (μ i:Measure C(ScalarUnitTime,ℝ)) (scalarGridCompactSet M R)ᶜ
      ≤(μ i:Measure C(ScalarUnitTime,ℝ)) {f | R< |f ⟨0,by norm_num⟩| }+ENNReal.ofReal (2*C/M^4) :=
        scalarGridCompactSet_compl_bound (μ i) C M R hC hM (hm i)
    _ ≤ENNReal.ofReal (ε.toReal/2)+ENNReal.ofReal (ε.toReal/2) := by
      rw [hi]
      exact add_le_add hR.le (ENNReal.ofReal_le_ofReal hbudget)
    _ = ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity),add_halves,ENNReal.ofReal_toReal htop]

end
end LSV
