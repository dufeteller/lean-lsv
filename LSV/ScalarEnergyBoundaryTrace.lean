import LSV.ScalarEnergyInitialTrace

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An energy identity proved only between strictly interior times extends
to both endpoints. Only continuity of the energy and L1 integrability of
the source are used; no endpoint density or derivative is assumed. -/
theorem scalar_energy_identity_to_both_endpoints
    (E f : ℝ → ℝ) (T : ℝ) (hE : Continuous E)
    (hf : IntegrableOn f (Icc 0 T))
    (he : ∀ s t : ℝ,0<s → s<t → t<T → E t-E s=∫ z in s..t,f z) :
    ∀ t∈Icc 0 T,E t-E 0=∫ z in 0..t,f z := by
  apply scalar_energy_identity_to_initial_time E f T hE hf
  intro s t hs hst htT
  rcases lt_or_eq_of_le htT with ht | ht
  · exact he s t hs hst ht
  subst t
  let δ := fun n : ℕ => T-((T-s)/2)*(1/((n:ℝ)+1))
  have hδlt (n : ℕ) : δ n<T := by
    dsimp [δ]
    have : 0<((T-s)/2)*(1/((n:ℝ)+1)) := by positivity
    linarith
  have hδgt (n : ℕ) : s<δ n := by
    have hh : (1:ℝ)/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr
      (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
    have hm := mul_le_mul_of_nonneg_left hh (show 0≤(T-s)/2 by linarith)
    dsimp [δ]
    linarith
  have hδlim : Tendsto δ atTop (𝓝 T) := by
    simpa only [mul_zero,sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((T-s)/2))
  have hδwithin : Tendsto δ atTop (𝓝[Icc s T] T) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδlim,
      Eventually.of_forall (fun n => ⟨(hδgt n).le,(hδlt n).le⟩)⟩
  have hfc : ContinuousOn (fun u => ∫ z in s..u,f z) (Icc s T) := by
    have hh : IntegrableOn f (uIcc s T) := by
      rw [uIcc_of_le hst.le]
      exact hf.mono_set (Icc_subset_Icc_left hs.le)
    simpa only [uIcc_of_le hst.le] using intervalIntegral.continuousOn_primitive_interval hh
  have hleft : Tendsto (fun n => E (δ n)-E s) atTop (𝓝 (E T-E s)) :=
    (hE.continuousAt.tendsto.comp hδlim).sub_const (E s)
  have hright : Tendsto (fun n => ∫ z in s..δ n,f z) atTop (𝓝 (∫ z in s..T,f z)) :=
    (hfc T ⟨hst.le,le_rfl⟩).tendsto.comp hδwithin
  have heq : (fun n => E (δ n)-E s)=(fun n => ∫ z in s..δ n,f z) :=
    funext (fun n => he s (δ n) hs (hδgt n) (hδlt n))
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end
end LSV
