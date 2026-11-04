import LSV.SymmetricEnergyChain

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Extend a positive-time energy identity to a possibly singular initial
law using only continuity of the kernel energy and integrability of its
source up to zero. -/
theorem scalar_energy_identity_to_initial_time
    (E f : ℝ → ℝ) (T : ℝ) (hE : Continuous E)
    (hf : IntegrableOn f (Icc 0 T))
    (he : ∀ s t : ℝ,0<s → s<t → t≤T → E t-E s=∫ z in s..t,f z) :
    ∀ t∈Icc 0 T,E t-E 0=∫ z in 0..t,f z := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with he0 | ht0
  · subst t
    simp
  let δ := fun n : ℕ => (t/2)*(1/((n:ℝ)+1))
  have hδpos (n : ℕ) : 0<δ n := by dsimp [δ]; positivity
  have hδlt (n : ℕ) : δ n<t := by
    have hh : (1:ℝ)/((n:ℝ)+1)≤1 := (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n : (0:ℝ)≤n)])
    have hm := mul_le_mul_of_nonneg_left hh (show 0≤t/2 by positivity)
    dsimp [δ]
    linarith
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (t/2)
  have hδwithin : Tendsto δ atTop (𝓝[Icc 0 t] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδlim,Eventually.of_forall (fun n=>⟨(hδpos n).le,(hδlt n).le⟩)⟩
  have hfc : ContinuousOn (fun s=>∫ z in s..t,f z) (Icc 0 t) := by
    have hh : IntegrableOn f (uIcc 0 t) := by
      rw [uIcc_of_le ht.1]
      exact hf.mono_set (Icc_subset_Icc_right ht.2)
    simpa only [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval_left hh
  have hleft : Tendsto (fun n=>E t-E (δ n)) atTop (𝓝 (E t-E 0)) :=
    tendsto_const_nhds.sub (hE.continuousAt.tendsto.comp hδlim)
  have hright : Tendsto (fun n=>∫ z in δ n..t,f z) atTop (𝓝 (∫ z in 0..t,f z)) :=
    (hfc 0 ⟨le_rfl,ht.1⟩).tendsto.comp hδwithin
  have heq : (fun n=>E t-E (δ n))=(fun n=>∫ z in δ n..t,f z) :=
    funext (fun n=>he (δ n) t (hδpos n) (hδlt n) ht.2)
  rw [heq] at hleft
  exact tendsto_nhds_unique hleft hright

end
end LSV
