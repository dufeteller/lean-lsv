import LSV.LpFunctionalDualPower

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Compatible local densities glue without loss of their common power
budget. All local pieces are constructed before this theorem is used; the
conclusion supplies one global representative, not an exponent-dependent
subsequence of the original approximations. -/
theorem local_lp_densities_glue
    (A : ℕ→Set Ω) (hA : ∀ n, MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n,A n = univ)
    (D : ℕ→Ω→ℝ) (hDm : ∀ n,Measurable (D n))
    (r : ℝ) (hr : 0<r) (B : ℝ)
    (hi : ∀ n,Integrable (fun z=>|D n z|^r) (μ.restrict (A n)))
    (hb : ∀ n,(∫ z in A n,|D n z|^r ∂μ)≤B)
    (hc : ∀ n m,n≤m→D n =ᵐ[μ.restrict (A n)] D m) :
    ∃ G : Ω→ℝ,Measurable G ∧ MemLp G (ENNReal.ofReal r) μ ∧
      Integrable (fun z=>|G z|^r) μ ∧ (∫ z,|G z|^r ∂μ)≤B ∧
      ∀ n,G =ᵐ[μ.restrict (A n)] D n := by
  classical
  letI : (n : ℕ) → DecidablePred (A n) := fun _ => Classical.decPred _
  have hex (z : Ω) : ∃ n,z∈A n := iUnion_eq_univ_iff.mp hcover z
  let idx (z : Ω) := Nat.find (hex z)
  let G (z : Ω) := D (idx z) z
  have hGm : Measurable G := Measurable.find hDm hA hex
  have hall : ∀ᵐ z ∂μ,∀ n m,n≤m→z∈A n→D n z=D m z := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro m
    by_cases h:n≤m
    · exact ((ae_restrict_iff' (hA n)).mp (hc n m h)).mono (fun z hz _=>hz)
    · exact ae_of_all _ (fun z hn=>False.elim (h hn))
  have hGn (n : ℕ) : G =ᵐ[μ.restrict (A n)] D n := by
    apply (ae_restrict_iff' (hA n)).mpr
    filter_upwards [hall] with z hz hzn
    exact hz (idx z) n (Nat.find_min' (hex z) hzn) (Nat.find_spec (hex z))
  let F (n : ℕ) := (A n).indicator (fun z=>|D n z|^r)
  have hFi (n : ℕ) : Integrable (F n) μ := (integrable_indicator_iff (hA n)).mpr (hi n)
  have hFn (n : ℕ) (z : Ω) : 0≤F n z :=
    indicator_nonneg (fun z _=>Real.rpow_nonneg (abs_nonneg _) _) z
  have hFb (n : ℕ) : (∫ z,F n z ∂μ)≤B := by
    rw [show F n=(A n).indicator (fun z=>|D n z|^r) from rfl,integral_indicator (hA n)]
    exact hb n
  have hlim : ∀ᵐ z ∂μ,Tendsto (fun n=>F n z) atTop (𝓝 (|G z|^r)) := by
    filter_upwards [hall] with z hz
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (idx z)] with n hn
    have hzin : z∈A (idx z) := Nat.find_spec (hex z)
    have hzn : z∈A n := hmono hn hzin
    dsimp only [F]
    rw [indicator_of_mem hzn]
    exact congrArg (fun v : ℝ=>|v|^r) (hz (idx z) n hn hzin)
  obtain ⟨hGi,hGb⟩ := nonnegative_fatou_bound F (fun z=>|G z|^r) B hFi
    (hGm.norm.pow_const r).aestronglyMeasurable (fun n=>ae_of_all _ (hFn n))
    (ae_of_all _ (fun z=>Real.rpow_nonneg (abs_nonneg _) _)) hFb hlim
  have hm : MemLp G (ENNReal.ofReal r) μ := by
    apply (integrable_norm_rpow_iff hGm.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hr.le] using hGi
  exact ⟨G,hGm,hm,hGi,hGb,hGn⟩

end
end LSV
