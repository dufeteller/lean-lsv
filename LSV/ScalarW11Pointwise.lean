import LSV.SelectedEntropyDistribution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Elementary W1,1 bound on an interval, derived directly from FTC.
It will supply the actual density L2 budget, not an extra moment premise. -/
theorem scalar_interval_W11_bound (F D : ℝ → ℝ) (L x : ℝ) (hL : 0<L)
    (hF : Continuous F) (hD : Continuous D) (hd : ∀ t, HasDerivAt F (D t) t)
    (hx : x∈Icc 0 L) :
    F x ≤ (∫ y in Icc 0 L, F y)/L+(∫ y in Icc 0 L, |D y|) := by
  have hpoint : ∀ y∈Icc 0 L,
      F x≤F y+(∫ t in Icc 0 L, |D t|) := by
    intro y hy
    have hi : (∫ t in y..x, D t)=F x-F y :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hD.intervalIntegrable y x)
    have hb := intervalIntegral.norm_integral_le_abs_integral_norm (f := D) (a := y) (b := x) (μ := volume)
    have hs : uIoc y x ⊆ uIoc 0 L := by
      rw [uIoc_of_le hL.le]
      intro t ht
      change min y x<t ∧ t≤max y x at ht
      exact ⟨(le_min hy.1 hx.1).trans_lt ht.1,ht.2.trans (max_le hy.2 hx.2)⟩
    have hm := intervalIntegral.abs_integral_mono_interval hs
      (ae_of_all (volume.restrict (uIoc 0 L)) (fun t => abs_nonneg (D t))) (hD.abs.intervalIntegrable 0 L)
    rw [hi] at hb
    simp only [Real.norm_eq_abs] at hb
    have hnon : 0≤∫ t in (0:ℝ)..L, |D t| :=
      intervalIntegral.integral_nonneg hL.le (fun t _ => abs_nonneg _)
    rw [abs_of_nonneg hnon,intervalIntegral.integral_of_le hL.le,
      ← integral_Icc_eq_integral_Ioc] at hm
    linarith [le_abs_self (F x-F y)]
  have hmi := integral_mono_ae (μ := volume.restrict (Icc 0 L)) (integrable_const (F x))
    ((hF.add continuous_const).integrableOn_Icc (a:=0) (b:=L))
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hpoint y hy))
  simp only [Pi.add_apply] at hmi
  rw [integral_add hF.integrableOn_Icc (integrable_const _)] at hmi
  have hc (c : ℝ) : (∫ _y in Icc (0:ℝ) L, c)=L*c := by
    rw [integral_const]
    simp [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal hL.le]
  rw [hc,hc] at hmi
  have he : (∫ y in Icc 0 L, F y)/L+(∫ y in Icc 0 L, |D y|)=
      ((∫ y in Icc 0 L, F y)+L*(∫ y in Icc 0 L, |D y|))/L := by
    field_simp <;> ring
  rw [he]
  exact (le_div_iff₀ hL).mpr (by nlinarith)
end
end LSV
