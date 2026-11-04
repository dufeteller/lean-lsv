import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

open Set Filter MeasureTheory
open scoped Topology BigOperators BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

abbrev ScalarUnitTime := Icc (0:ℝ) 1

/-- A 32-adic grid. The choice 32 makes the fourth-moment tail series geometric
when increment thresholds decay as 2^(-n). Endpoints are included. -/
def scalarUnitGrid (n k : ℕ) : ScalarUnitTime :=
  ⟨min 1 ((k:ℝ)/(32:ℝ)^n),⟨le_min (by norm_num) (by positivity),min_le_left _ _⟩⟩

theorem scalarUnitGrid_val (n k : ℕ) (hk : k≤32^n) :
    (scalarUnitGrid n k : ℝ)=(k:ℝ)/(32:ℝ)^n := by
  apply min_eq_right
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show (k:ℝ)≤(32^n:ℕ) from Nat.cast_le.mpr hk)

def scalarLeftGridIndex (n : ℕ) (u : ScalarUnitTime) : ℕ := ⌊(32:ℝ)^n*u.1⌋₊
def scalarLeftGrid (n : ℕ) (u : ScalarUnitTime) : ScalarUnitTime :=
  scalarUnitGrid n (scalarLeftGridIndex n u)

theorem scalarLeftGridIndex_le (n : ℕ) (u : ScalarUnitTime) : scalarLeftGridIndex n u≤32^n := by
  apply Nat.floor_le_of_le
  simpa using mul_le_mul_of_nonneg_left u.property.2 (show 0≤(32:ℝ)^n by positivity)

theorem scalarLeftGrid_approx (n : ℕ) (u : ScalarUnitTime) :
    (scalarLeftGrid n u : ℝ)≤u.1 ∧ u.1-(scalarLeftGrid n u : ℝ)≤(1/32:ℝ)^n := by
  change (scalarUnitGrid n (scalarLeftGridIndex n u) : ℝ)≤u.1 ∧
    u.1-(scalarUnitGrid n (scalarLeftGridIndex n u):ℝ)≤(1/32:ℝ)^n
  rw [scalarUnitGrid_val n _ (scalarLeftGridIndex_le n u)]
  have hf := Nat.floor_le (mul_nonneg (show 0≤(32:ℝ)^n by positivity) u.property.1)
  have hg := Nat.lt_floor_add_one ((32:ℝ)^n*u.1)
  change ((scalarLeftGridIndex n u:ℕ):ℝ)≤(32:ℝ)^n*u.1 at hf
  change (32:ℝ)^n*u.1<(scalarLeftGridIndex n u:ℝ)+1 at hg
  constructor
  · exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hf])
  · rw [div_pow,one_pow]
    apply (le_div_iff₀ (show 0<(32:ℝ)^n by positivity)).mpr
    have he : (u.1-(scalarLeftGridIndex n u:ℝ)/(32:ℝ)^n)*(32:ℝ)^n=
        (32:ℝ)^n*u.1-(scalarLeftGridIndex n u:ℝ) := by field_simp
    rw [he]
    linarith

theorem scalarLeftGrid_tendsto (u : ScalarUnitTime) :
    Tendsto (fun n=>scalarLeftGrid n u) atTop (𝓝 u) := by
  apply tendsto_subtype_rng.mpr
  have hh : Tendsto (fun n=>(scalarLeftGrid n u:ℝ)-u.1) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n=>?_) (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ)≤1/32) (by norm_num))
    rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (scalarLeftGrid_approx n u).1)]
    simpa only [neg_sub] using (scalarLeftGrid_approx n u).2
  simpa using hh.add_const u.1

theorem scalarLeftGridIndex_refine (n : ℕ) (u : ScalarUnitTime) :
    32*scalarLeftGridIndex n u≤scalarLeftGridIndex (n+1) u ∧
    scalarLeftGridIndex (n+1) u≤32*scalarLeftGridIndex n u+31 := by
  have hf := Nat.floor_le (mul_nonneg (show 0≤(32:ℝ)^n by positivity) u.property.1)
  have hg := Nat.lt_floor_add_one ((32:ℝ)^n*u.1)
  have hf' := Nat.floor_le (mul_nonneg (show 0≤(32:ℝ)^(n+1) by positivity) u.property.1)
  have hlow : (32*scalarLeftGridIndex n u:ℕ)≤scalarLeftGridIndex (n+1) u := by
    apply Nat.le_floor
    simp only [Nat.cast_mul,Nat.cast_ofNat,pow_succ,scalarLeftGridIndex]
    nlinarith [hf]
  have hupp : scalarLeftGridIndex (n+1) u<32*(scalarLeftGridIndex n u+1) := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    simp only [scalarLeftGridIndex,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,pow_succ]
    rw [pow_succ] at hf'
    nlinarith [hg,hf']
  exact ⟨hlow,by omega⟩

def ScalarGridControl (f : C(ScalarUnitTime,ℝ)) (M : ℝ) : Prop :=
  ∀ n k,k<32^n → dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n (k+1)))≤M*(1/2:ℝ)^n

theorem scalarGridControl_interval (f : C(ScalarUnitTime,ℝ)) (M : ℝ)
    (hf : ScalarGridControl f M) (n k l : ℕ) (hkl : k≤l) (hl : l≤32^n) :
    dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n l))≤(l-k:ℕ)* (M*(1/2:ℝ)^n) := by
  calc dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n l))
      ≤∑ i∈Finset.Ico k l,dist (f (scalarUnitGrid n i)) (f (scalarUnitGrid n (i+1))) :=
        dist_le_Ico_sum_dist (fun i=>f (scalarUnitGrid n i)) hkl
    _ ≤∑ _i∈Finset.Ico k l,M*(1/2:ℝ)^n :=
      Finset.sum_le_sum (fun i hi=>hf n i ((Finset.mem_Ico.mp hi).2.trans_le hl))
    _ = _ := by simp

theorem scalarGridControl_refine (f : C(ScalarUnitTime,ℝ)) (M : ℝ) (hM : 0≤M)
    (hf : ScalarGridControl f M) (n : ℕ) (u : ScalarUnitTime) :
    dist (f (scalarLeftGrid n u)) (f (scalarLeftGrid (n+1) u))≤31*M*(1/2:ℝ)^(n+1) := by
  have hi := scalarLeftGridIndex_refine n u
  have he : scalarLeftGrid n u=scalarUnitGrid (n+1) (32*scalarLeftGridIndex n u) := by
    apply Subtype.ext
    change (scalarUnitGrid n (scalarLeftGridIndex n u):ℝ)=_
    rw [scalarUnitGrid_val n _ (scalarLeftGridIndex_le n u),
      scalarUnitGrid_val (n+1) _ (hi.1.trans (scalarLeftGridIndex_le (n+1) u))]
    simp only [Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    field_simp
  rw [he]
  have hb := scalarGridControl_interval f M hf (n+1) _ _ hi.1 (scalarLeftGridIndex_le (n+1) u)
  change dist _ (f (scalarLeftGrid (n+1) u))≤_ at hb
  apply hb.trans
  have hcount : ((scalarLeftGridIndex (n+1) u-32*scalarLeftGridIndex n u:ℕ):ℝ)≤31 := by
    exact_mod_cast (show scalarLeftGridIndex (n+1) u-32*scalarLeftGridIndex n u≤31 by omega)
  nlinarith [mul_le_mul_of_nonneg_right hcount (show 0≤M*(1/2:ℝ)^(n+1) by positivity)]

theorem scalarGridControl_tail (f : C(ScalarUnitTime,ℝ)) (M : ℝ) (hM : 0≤M)
    (hf : ScalarGridControl f M) (n : ℕ) (u : ScalarUnitTime) :
    dist (f (scalarLeftGrid n u)) (f u)≤31*M*(1/2:ℝ)^n := by
  have hu : Tendsto (fun k=>f (scalarLeftGrid k u)) atTop (𝓝 (f u)) :=
    f.continuous.continuousAt.tendsto.comp (scalarLeftGrid_tendsto u)
  have hstep (k : ℕ) : dist (f (scalarLeftGrid k u)) (f (scalarLeftGrid (k+1) u))≤
      (31*M/2)*(1/2:ℝ)^k := by
    convert scalarGridControl_refine f M hM hf k u using 1
    rw [pow_succ]
    ring
  have hb := dist_le_of_le_geometric_of_tendsto (1/2:ℝ) (31*M/2) (by norm_num)
    hstep hu n
  convert hb using 1
  ring

theorem scalarLeftGridIndex_near (n : ℕ) (s t : ScalarUnitTime) (hst : s.1≤t.1)
    (hd : t.1-s.1<(1/32:ℝ)^n) :
    scalarLeftGridIndex n s≤scalarLeftGridIndex n t ∧
    scalarLeftGridIndex n t≤scalarLeftGridIndex n s+1 := by
  have hb : 0<(32:ℝ)^n := by positivity
  have hlow : scalarLeftGridIndex n s≤scalarLeftGridIndex n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hst hb.le)
  have ht := Nat.floor_le (mul_nonneg hb.le t.property.1)
  have hs := Nat.lt_floor_add_one ((32:ℝ)^n*s.1)
  rw [div_pow,one_pow,lt_div_iff₀ hb] at hd
  have hupp : scalarLeftGridIndex n t<scalarLeftGridIndex n s+2 := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    simp only [scalarLeftGridIndex,Nat.cast_add,Nat.cast_ofNat]
    nlinarith
  exact ⟨hlow,by omega⟩

theorem scalarGridControl_modulus (f : C(ScalarUnitTime,ℝ)) (M : ℝ) (hM : 0≤M)
    (hf : ScalarGridControl f M) (n : ℕ) (s t : ScalarUnitTime)
    (hd : dist s t<(1/32:ℝ)^n) :
    dist (f s) (f t)≤63*M*(1/2:ℝ)^n := by
  suffices hh : ∀ s t : ScalarUnitTime,s.1≤t.1 → dist s t<(1/32:ℝ)^n →
      dist (f s) (f t)≤63*M*(1/2:ℝ)^n by
    rcases le_total s.1 t.1 with hst|hts
    · exact hh s t hst hd
    · simpa only [dist_comm] using hh t s hts (by simpa only [dist_comm] using hd)
  intro s t hst hd
  have hdelta : t.1-s.1<(1/32:ℝ)^n := by
    simpa only [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] using hd
  have hi := scalarLeftGridIndex_near n s t hst hdelta
  have hm := scalarGridControl_interval f M hf n _ _ hi.1 (scalarLeftGridIndex_le n t)
  have hcount : ((scalarLeftGridIndex n t-scalarLeftGridIndex n s:ℕ):ℝ)≤1 := by
    exact_mod_cast (show scalarLeftGridIndex n t-scalarLeftGridIndex n s≤1 by omega)
  have hm' : dist (f (scalarLeftGrid n s)) (f (scalarLeftGrid n t))≤M*(1/2:ℝ)^n := by
    apply hm.trans
    nlinarith [mul_le_mul_of_nonneg_right hcount (show 0≤M*(1/2:ℝ)^n by positivity)]
  have hs := scalarGridControl_tail f M hM hf n s
  have ht := scalarGridControl_tail f M hM hf n t
  rw [dist_comm] at hs
  have htr := dist_triangle (f s) (f (scalarLeftGrid n s)) (f t)
  have htr' := dist_triangle (f (scalarLeftGrid n s)) (f (scalarLeftGrid n t)) (f t)
  nlinarith

theorem scalarGridControl_bound (f : C(ScalarUnitTime,ℝ)) (M R : ℝ) (hM : 0≤M)
    (hf : ScalarGridControl f M) (hR : |f ⟨0,by norm_num⟩|≤R) (u : ScalarUnitTime) :
    |f u|≤R+32*M := by
  have ht := scalarGridControl_tail f M hM hf 0 u
  have hg := scalarGridControl_interval f M hf 0 0 (scalarLeftGridIndex 0 u)
    (Nat.zero_le _) (scalarLeftGridIndex_le 0 u)
  have hi : (scalarLeftGridIndex 0 u:ℝ)≤1 := by exact_mod_cast scalarLeftGridIndex_le 0 u
  have hz : scalarUnitGrid 0 0=⟨0,by norm_num⟩ := by ext; norm_num [scalarUnitGrid]
  rw [hz] at hg
  simp only [pow_zero,mul_one,Nat.sub_zero] at hg ht
  change dist (f ⟨0,by norm_num⟩) (f (scalarLeftGrid 0 u))≤_ at hg
  have htr := dist_triangle (f ⟨0,by norm_num⟩) (f (scalarLeftGrid 0 u)) (f u)
  have hn := dist_triangle (f u) (f ⟨0,by norm_num⟩) 0
  simp only [Real.dist_eq,sub_zero] at hn
  rw [abs_sub_comm (f u)] at hn
  simp only [Real.dist_eq] at htr ht hg
  nlinarith [mul_le_mul_of_nonneg_right hi hM]

def scalarGridCompactSet (M R : ℝ) : Set C(ScalarUnitTime,ℝ) :=
  {f | |f ⟨0,by norm_num⟩|≤R ∧ ScalarGridControl f M}

theorem scalarGridCompactSet_closed (M R : ℝ) : IsClosed (scalarGridCompactSet M R) := by
  change IsClosed ({f : C(ScalarUnitTime,ℝ) | |f ⟨0,by norm_num⟩|≤R} ∩
    {f | ScalarGridControl f M})
  apply IsClosed.inter
  · exact isClosed_le (by fun_prop) continuous_const
  · change IsClosed {f : C(ScalarUnitTime,ℝ) | ∀ n k,k<32^n →
      dist (f (scalarUnitGrid n k)) (f (scalarUnitGrid n (k+1)))≤M*(1/2:ℝ)^n}
    simp only [ofPred_forall]
    exact isClosed_iInter (fun n=>isClosed_iInter (fun k=>isClosed_iInter
      (fun _=>isClosed_le (by fun_prop) continuous_const)))

theorem scalarGridCompactSet_equicontinuous (M R : ℝ) (hM : 0≤M) :
    Equicontinuous ((↑) : scalarGridCompactSet M R → ScalarUnitTime → ℝ) := by
  intro s
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hl : Tendsto (fun n : ℕ=>63*M*(1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num)).const_mul (63*M)
  obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds hε)).exists
  refine ⟨(1/32:ℝ)^n,by positivity,?_⟩
  intro t ht f
  exact (scalarGridControl_modulus f.val M hM f.property.2 n s t
    (by simpa only [dist_comm] using ht)).trans_lt hn

/-- Closed grid constraints give a genuinely compact set in the uniform topology. -/
theorem scalarGridCompactSet_isCompact (M R : ℝ) (hM : 0≤M) :
    IsCompact (scalarGridCompactSet M R) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (α:=ScalarUnitTime) (β:=ℝ)
  let S := e '' scalarGridCompactSet M R
  have hcont : Equicontinuous ((↑) : S → ScalarUnitTime → ℝ) := by
    have hh := (scalarGridCompactSet_equicontinuous M R hM).comp
      (fun f : S=>⟨e.symm f.val,by
        obtain ⟨g,hg,he⟩ := f.property
        simpa [← he] using hg⟩)
    convert hh using 1
    funext f u
    rfl
  have hb (f : ScalarUnitTime →ᵇ ℝ) (u : ScalarUnitTime) (hf : f∈S) :
      f u∈Icc (-(R+32*M)) (R+32*M) := by
    obtain ⟨g,hg,rfl⟩ := hf
    exact abs_le.mp (scalarGridControl_bound g M R hM hg.2 hg.1 u)
  have hc := BoundedContinuousFunction.arzela_ascoli
    (Icc (-(R+32*M)) (R+32*M)) isCompact_Icc S hb hcont
  apply IsCompact.of_isClosed_subset (hc.image e.symm.continuous)
    (scalarGridCompactSet_closed M R)
  intro f hf
  exact ⟨e f,subset_closure ⟨f,hf,rfl⟩,e.symm_apply_apply f⟩

end
end LSV
