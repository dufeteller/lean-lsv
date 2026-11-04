import LSV.ScalarSDEPathFields
import LSV.ScalarNaturalPathFiltration

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A bound for every coordinate square controls the actual path norm. -/
theorem continuousPath_norm_square_le {ι : Type*} [TopologicalSpace ι]
    [CompactSpace ι] (z : C(ι,ℝ)) (B : ℝ) (hB : 0≤B)
    (hb : ∀ t,(z t)^2≤B) : ‖z‖^2≤B := by
  have hn : ‖z‖≤Real.sqrt B := (z.norm_le (Real.sqrt_nonneg _)).mpr (fun t => by
    have ht := hb t
    have hs := Real.sq_sqrt hB
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa only [sq_abs,hs] using ht))
  simpa only [Real.sq_sqrt hB] using pow_le_pow_left₀ (norm_nonneg _) hn 2

/-- Time Cauchy--Schwarz controls the supremum of a primitive on every
prefix. The integrand need only be measurable and bounded. -/
theorem continuous_primitive_prefix_square_bound
    (T : ℝ) (hT : 0≤T) (F : ℝ → ℝ) (hF : Measurable F)
    (C : ℝ) (hb : ∀ s,|F s|≤C) (z : C(Icc (0:ℝ) T,ℝ))
    (hz : ∀ t,z t=∫ s in Ioc 0 t.1,F s) (t : Icc (0:ℝ) T) :
    ‖scalarStoppedPath t z‖^2≤T*(∫ s in Ioc 0 t.1,(F s)^2) := by
  have hsq (u : ℝ) : MemLp F 2 (volume.restrict (Ioc 0 u)) :=
    (memLp_const C).mono' hF.aestronglyMeasurable (ae_of_all _ hb)
  have hnon : 0≤∫ s in Ioc 0 t.1,(F s)^2 := integral_nonneg (fun _ => sq_nonneg _)
  apply continuousPath_norm_square_le _ _ (mul_nonneg hT hnon)
  intro u
  rw [scalarStoppedPath_apply,hz]
  have hcs := square_integral_le_mass_mul_square (volume.restrict (Ioc 0 (min u t).1)) F (hsq _)
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.toReal_ofReal (min u t).2.1] at hcs
  have hmono : (∫ s in Ioc 0 (min u t).1,(F s)^2)≤∫ s in Ioc 0 t.1,(F s)^2 := by
    apply setIntegral_mono_set (hsq t.1).integrable_sq (ae_of_all _ (fun _ => sq_nonneg _))
    exact ae_of_all _ (fun s hs => ⟨hs.1,hs.2.trans (min_le_right u t)⟩)
  apply hcs.trans
  exact (mul_le_mul_of_nonneg_left hmono (min u t).2.1).trans
    (mul_le_mul_of_nonneg_right (min u t).2.2 hnon)

/-- A three-term decomposition gives a pathwise bound without a separate
moment of either initial position. Only their difference occurs. -/
theorem continuousPath_difference_square_decomposition
    (T : ℝ) (hT : 0≤T) (X Y J A : C(Icc (0:ℝ) T,ℝ))
    (he : ∀ t,X t-Y t=(X ⟨0,le_rfl,hT⟩-Y ⟨0,le_rfl,hT⟩)+J t-A t/2)
    (t : Icc (0:ℝ) T) :
    ‖scalarStoppedPath t (X-Y)‖^2≤
      3*(X ⟨0,le_rfl,hT⟩-Y ⟨0,le_rfl,hT⟩)^2+
      3*‖scalarStoppedPath t J‖^2+(3/4:ℝ)*‖scalarStoppedPath t A‖^2 := by
  have hB : 0≤3*(X ⟨0,le_rfl,hT⟩-Y ⟨0,le_rfl,hT⟩)^2+
      3*‖scalarStoppedPath t J‖^2+(3/4:ℝ)*‖scalarStoppedPath t A‖^2 := by positivity
  apply continuousPath_norm_square_le _ _ hB
  intro u
  change (X (min u t)-Y (min u t))^2≤_
  rw [he]
  have hJ := pow_le_pow_left₀ (norm_nonneg _) ((scalarStoppedPath t J).norm_coe_le_norm u) 2
  have hA := pow_le_pow_left₀ (norm_nonneg _) ((scalarStoppedPath t A).norm_coe_le_norm u) 2
  simp only [scalarStoppedPath_apply,Real.norm_eq_abs,sq_abs] at hJ hA
  have hi (a b c : ℝ) : (a+b-c/2)^2≤3*a^2+3*b^2+(3/4:ℝ)*c^2 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a+c/2),sq_nonneg (b+c/2)]
  exact (hi _ _ _).trans (by nlinarith only [hJ,hA])

end
end LSV
