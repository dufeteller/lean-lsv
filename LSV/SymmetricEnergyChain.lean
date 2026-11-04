import LSV.FiniteCellInterpolation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

def energyMesh (T : ℝ) (n : ℕ) : ℝ := T/((n:ℝ)+1)

def energyEndpoint (T : ℝ) (n : ℕ) (right : Bool) (i : Fin (n+1)) : ℝ :=
  ((i.val:ℝ)+(if right then 1 else 0))*energyMesh T n

def energySourceStep (g : ℝ × ℝ → ℝ) (T : ℝ) (n : ℕ) (right : Bool) (t : ℝ) : ℝ :=
  ∑ i : Fin (n+1), (gridTimeCell (energyMesh T n) i).indicator
    (fun s => g (s,energyEndpoint T n right i)) t

theorem energyMesh_pos (T : ℝ) (hT : 0<T) (n : ℕ) : 0<energyMesh T n := by
  unfold energyMesh
  positivity

theorem energyMesh_length (T : ℝ) (n : ℕ) : ((n+1:ℕ):ℝ)*energyMesh T n=T := by
  simp only [energyMesh,Nat.cast_add,Nat.cast_one]
  field_simp

theorem energyEndpoint_mem (T : ℝ) (hT : 0≤T) (n : ℕ) (right : Bool)
    (i : Fin (n+1)) : energyEndpoint T n right i ∈ Icc 0 T := by
  have hτ : 0≤energyMesh T n := div_nonneg hT (by positivity)
  have hi : (i.val:ℝ)+1≤((n+1:ℕ):ℝ) := by exact_mod_cast i.isLt
  have hb := mul_le_mul_of_nonneg_right hi hτ
  rw [energyMesh_length] at hb
  cases right <;> simp only [energyEndpoint,Bool.false_eq_true,ite_false,ite_true,add_zero]
  · constructor
    · positivity
    · nlinarith
  · constructor
    · positivity
    · exact hb

theorem energySourceStep_on_cell (g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (n : ℕ) (right : Bool) (i : Fin (n+1)) (t : ℝ)
    (ht : t ∈ gridTimeCell (energyMesh T n) i) :
    energySourceStep g T n right t = g (t,energyEndpoint T n right i) := by
  unfold energySourceStep
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => hji (gridTimeCell_unique _ (energyMesh_pos T hT n) j i t hj ht)) _
  · simp

theorem energyEndpoint_distance (T : ℝ) (n : ℕ) (right : Bool)
    (i : Fin (n+1)) (t : ℝ) (ht : t ∈ gridTimeCell (energyMesh T n) i) :
    dist (energyEndpoint T n right i) t ≤ energyMesh T n := by
  change (i.val:ℝ)*energyMesh T n<t ∧ t≤((i.val:ℝ)+1)*energyMesh T n at ht
  rw [Real.dist_eq,abs_le]
  cases right <;> simp only [energyEndpoint,Bool.false_eq_true,ite_false,ite_true,add_zero] <;>
    constructor <;> linarith [ht.1,ht.2]

theorem energySourceStep_tendsto (g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hc : ∀ s∈Icc 0 T, ContinuousOn (fun r => g (s,r)) (Icc 0 T))
    (right : Bool) (t : ℝ) (ht : t∈Ioc 0 T) :
    Tendsto (fun n => energySourceStep g T n right t) atTop (𝓝 (g (t,t))) := by
  have hcover (n : ℕ) : ∃ i : Fin (n+1), t∈gridTimeCell (energyMesh T n) i :=
    gridTimeCell_cover _ t (by simpa only [energyMesh_length] using ht)
  let i := fun n => Classical.choose (hcover n)
  have hi (n : ℕ) : t∈gridTimeCell (energyMesh T n) (i n) := Classical.choose_spec (hcover n)
  have hmesh : Tendsto (energyMesh T) atTop (𝓝 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul T
    change Tendsto (fun n : ℕ => T/((n:ℝ)+1)) atTop (𝓝 0)
    simpa only [mul_one_div,energyMesh,mul_zero] using h
  have he : Tendsto (fun n => energyEndpoint T n right (i n)) atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hmesh.eventually (gt_mem_nhds hε)] with n hn
    exact (energyEndpoint_distance T n right (i n) t (hi n)).trans_lt hn
  have he' : Tendsto (fun n => energyEndpoint T n right (i n)) atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall (fun n => energyEndpoint_mem T hT.le n right (i n))⟩
  have hh := ((hc t ⟨ht.1.le,ht.2⟩) t ⟨ht.1.le,ht.2⟩).tendsto.comp he'
  simpa only [Function.comp_def,energySourceStep_on_cell g T hT _ right _ t (hi _)] using hh

/-- Each endpoint-frozen source is integrable on its cell. -/
theorem energySourceStep_integrable (g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hi : ∀ r∈Icc 0 T, IntegrableOn (fun s=>g (s,r)) (Ioc 0 T))
    (n : ℕ) (right : Bool) : Integrable (energySourceStep g T n right) := by
  apply integrable_finsetSum
  intro i _
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  apply (hi _ (energyEndpoint_mem T hT.le n right i)).mono_set
  simpa only [energyMesh_length, gridTimeCell] using gridTimeCell_subset (energyMesh T n) (energyMesh_pos T hT n).le i

theorem energySourceStep_integral (g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hi : ∀ r∈Icc 0 T, IntegrableOn (fun s=>g (s,r)) (Ioc 0 T))
    (n : ℕ) (right : Bool) :
    (∫ s,energySourceStep g T n right s)=
      ∑ i : Fin (n+1), ∫ s in energyEndpoint T n false i..energyEndpoint T n true i,
        g (s,energyEndpoint T n right i) := by
  unfold energySourceStep
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    unfold gridTimeCell
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le]
    · simp only [energyEndpoint, ite_true, Bool.false_eq_true, ite_false, add_zero]
    · simp only [energyEndpoint,ite_true,Bool.false_eq_true,ite_false,add_zero]
      nlinarith [energyMesh_pos T hT n]
  · intro i _
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
    apply (hi _ (energyEndpoint_mem T hT.le n right i)).mono_set
    simpa only [energyMesh_length, gridTimeCell] using gridTimeCell_subset (energyMesh T n) (energyMesh_pos T hT n).le i

theorem energySourceStep_integral_restrict (g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (n : ℕ) (right : Bool) :
    (∫ s in Ioc 0 T,energySourceStep g T n right s)=∫ s,energySourceStep g T n right s := by
  rw [← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases ht : t∈Ioc 0 T
  · exact indicator_of_mem ht _
  · rw [indicator_of_notMem ht]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply indicator_of_notMem
    intro hc
    apply ht
    simpa only [energyMesh_length] using
      gridTimeCell_subset (energyMesh T n) (energyMesh_pos T hT n).le i hc

/-- The partition identity for a symmetric pairing. Only integrated column
identities are used; no classical time derivative is assumed. -/
theorem symmetric_energy_partition (C g : ℝ × ℝ → ℝ) (T : ℝ) (hT : 0<T)
    (hs : ∀ s∈Icc 0 T, ∀ r∈Icc 0 T,C (s,r)=C (r,s))
    (hi : ∀ r∈Icc 0 T, IntegrableOn (fun s=>g (s,r)) (Ioc 0 T))
    (he : ∀ r∈Icc 0 T, ∀ s∈Icc 0 T, ∀ t∈Icc 0 T,
      C (t,r)-C (s,r)=∫ z in s..t,g (z,r)) (n : ℕ) :
    C (T,T)-C (0,0)=(∫ s,energySourceStep g T n false s)+
      ∫ s,energySourceStep g T n true s := by
  rw [energySourceStep_integral g T hT hi,energySourceStep_integral g T hT hi,← Finset.sum_add_distrib]
  have hcell (i : Fin (n+1)) :
      (∫ z in energyEndpoint T n false i..energyEndpoint T n true i,g (z,energyEndpoint T n false i))+
      (∫ z in energyEndpoint T n false i..energyEndpoint T n true i,g (z,energyEndpoint T n true i))=
      C (energyEndpoint T n true i,energyEndpoint T n true i)-
      C (energyEndpoint T n false i,energyEndpoint T n false i) := by
    rw [← he _ (energyEndpoint_mem T hT.le n false i) _ (energyEndpoint_mem T hT.le n false i)
      _ (energyEndpoint_mem T hT.le n true i),
      ← he _ (energyEndpoint_mem T hT.le n true i) _ (energyEndpoint_mem T hT.le n false i)
      _ (energyEndpoint_mem T hT.le n true i),
      hs _ (energyEndpoint_mem T hT.le n true i) _ (energyEndpoint_mem T hT.le n false i)]
    ring
  simp_rw [hcell]
  have htel := Finset.sum_range_sub (fun i : ℕ => C ((i:ℝ)*energyMesh T n,(i:ℝ)*energyMesh T n)) (n+1)
  rw [← Fin.sum_univ_eq_sum_range] at htel
  rw [energyMesh_length] at htel
  simpa only [energyEndpoint,ite_true,Bool.false_eq_true,ite_false,add_zero,
    Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_mul] using htel.symm

/-- Diagonal chain rule by symmetric partitions and dominated convergence.
It is valid for measurable time evolution and continuous second-variable
pairings, without differentiability of the coefficients in time. -/
theorem symmetric_energy_chain (C g : ℝ × ℝ → ℝ) (T B : ℝ) (hT : 0<T)
    (hs : ∀ s∈Icc 0 T, ∀ r∈Icc 0 T,C (s,r)=C (r,s))
    (hi : ∀ r∈Icc 0 T, IntegrableOn (fun s=>g (s,r)) (Ioc 0 T))
    (hc : ∀ s∈Icc 0 T, ContinuousOn (fun r=>g (s,r)) (Icc 0 T))
    (hb : ∀ s∈Icc 0 T, ∀ r∈Icc 0 T, ‖g (s,r)‖≤B)
    (he : ∀ r∈Icc 0 T, ∀ s∈Icc 0 T, ∀ t∈Icc 0 T,
      C (t,r)-C (s,r)=∫ z in s..t,g (z,r)) :
    C (T,T)-C (0,0)=2*∫ s in 0..T,g (s,s) := by
  have hlim (right : Bool) : Tendsto (fun n=>∫ s,energySourceStep g T n right s)
      atTop (𝓝 (∫ s in Ioc 0 T,g (s,s))) := by
    simp_rw [← energySourceStep_integral_restrict g T hT]
    apply tendsto_integral_of_dominated_convergence (fun _=>B)
    · intro n
      exact (energySourceStep_integrable g T hT hi n right).aestronglyMeasurable.restrict
    · exact integrable_const B
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      obtain ⟨i,hi⟩ := gridTimeCell_cover (N := n+1) (energyMesh T n) t (by simpa only [energyMesh_length] using ht)
      rw [energySourceStep_on_cell g T hT n right i t hi]
      exact hb t ⟨ht.1.le,ht.2⟩ _ (energyEndpoint_mem T hT.le n right i)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact energySourceStep_tendsto g T hT hc right t ht
  have hl := (hlim false).add (hlim true)
  have heq := fun n=> (symmetric_energy_partition C g T hT hs hi he n).symm
  simp_rw [heq] at hl
  have hh := tendsto_nhds_unique tendsto_const_nhds hl
  rw [intervalIntegral.integral_of_le hT.le]
  linarith

/-- Interval version, obtained by translation; no endpoint regularity is
lost when working on a positive-time subinterval. -/
theorem symmetric_energy_chain_interval (C g : ℝ × ℝ → ℝ) (a b B : ℝ) (hab : a<b)
    (hs : ∀ s∈Icc a b, ∀ r∈Icc a b,C (s,r)=C (r,s))
    (hi : ∀ r∈Icc a b, IntervalIntegrable (fun s=>g (s,r)) volume a b)
    (hc : ∀ s∈Icc a b, ContinuousOn (fun r=>g (s,r)) (Icc a b))
    (hb : ∀ s∈Icc a b, ∀ r∈Icc a b, ‖g (s,r)‖≤B)
    (he : ∀ r∈Icc a b, ∀ s∈Icc a b, ∀ t∈Icc a b,
      C (t,r)-C (s,r)=∫ z in s..t,g (z,r)) :
    C (b,b)-C (a,a)=2*∫ s in a..b,g (s,s) := by
  have hmem (s : ℝ) (hs : s∈Icc 0 (b-a)) : a+s∈Icc a b := by
    constructor <;> linarith [hs.1,hs.2]
  have hh := symmetric_energy_chain (fun z=>C (a+z.1,a+z.2))
    (fun z=>g (a+z.1,a+z.2)) (b-a) B (sub_pos.mpr hab)
    (fun s hs' r hr=>hs _ (hmem s hs') _ (hmem r hr)) (by
      intro r hr
      have hh := (hi (a+r) (hmem r hr)).comp_add_left a
      rw [sub_self] at hh
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (sub_nonneg.mpr hab.le)).mp hh)
    (by
      intro s hs'
      exact (hc _ (hmem s hs')).comp (continuous_const.add continuous_id).continuousOn hmem)
    (fun s hs' r hr=>hb _ (hmem s hs') _ (hmem r hr)) (by
      intro r hr s hs' t ht
      change C (a+t,a+r)-C (a+s,a+r)=∫ z in s..t,g (a+z,a+r)
      rw [intervalIntegral.integral_comp_add_left (fun z=>g (z,a+r)) a]
      exact he _ (hmem r hr) _ (hmem s hs') _ (hmem t ht))
  change C (a+(b-a),a+(b-a))-C (a+0,a+0)=2*∫ s in 0..b-a,g (a+s,a+s) at hh
  rw [intervalIntegral.integral_comp_add_left (fun s=>g (s,s)) a] at hh
  simpa only [add_zero,add_sub_cancel] using hh

end
end LSV
