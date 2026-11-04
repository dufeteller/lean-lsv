import LSV.WeakTorusIntervalCalculus
import LSV.WeakTorusCoordinateSwap

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A single common exceptional set supports all endpoint-matching factor
tests, after deriving the periodic trace from the original spacetime identity. -/
theorem periodic_factor_full_weak_fibres (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      HasPeriodicIntervalWeakDerivative Ly
        (fun y => p (tx.1,(tx.2,y))) (fun y => D (tx.1,(tx.2,y))) := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hp := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.1
  have hD := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.2.1
  have hf := periodic_factor_weak_fibres T Lx Ly hLx hLy p D hw
  have hmean := periodic_factor_weak_fibre_at T Lx Ly hLx p D hw (fun _ => 1)
    contDiff_const (fun _ => rfl)
  simp only [deriv_const,mul_zero,integral_zero,neg_zero,mul_one] at hmean
  filter_upwards [hp.prod_right_ae,hD.prod_right_ae,hf,hmean] with tx hpt hDt hft hmt
  obtain ⟨P,he,hAC,htrace,hd⟩ := weak_periodic_interval_ac_representative
    (fun y => p (tx.1,(tx.2,y))) (fun y => D (tx.1,(tx.2,y))) Ly hLy hpt hDt hft hmt.symm
  exact periodic_interval_weak_of_ac Ly hLy _ _ P he hAC htrace hd

/-- Price fibres of the same density and derivative, obtained by exact
coordinate permutation. -/
theorem periodic_price_full_weak_fibres (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (1,0)) :
    ∀ᵐ ty ∂activePriceMeasure T Ly,
      HasPeriodicIntervalWeakDerivative Lx
        (fun x => p (ty.1,(x,ty.2))) (fun x => D (ty.1,(x,ty.2))) := by
  have hh := periodic_factor_full_weak_fibres T Ly Lx hLy hLx
    (fun w => p (torusSpaceTimeSwap w)) (fun w => D (torusSpaceTimeSwap w))
    (periodic_weak_derivative_swap T Lx Ly p D (1,0) hw)
  simpa only [torusSpaceTimeSwap_apply] using hh

/-- Smooth spatial coefficients enter the scalar calculus without any time
smoothness assumption on the density or the prescribed scalar marginal. -/
theorem periodic_interval_weak_of_smooth (L : ℝ) (hL : 0<L)
    (p D : ℝ → ℝ) (hp : ContDiff ℝ ∞ p) (hd : ∀ y,HasDerivAt p (D y) y)
    (hper : p L=p 0) : HasPeriodicIntervalWeakDerivative L p D :=
  periodic_interval_weak_of_ac L hL p D p Filter.EventuallyEq.rfl
    (hp.of_le (by simp : (1:ℕ∞)≤∞)).contDiffOn.absolutelyContinuousOnInterval hper
    (ae_of_all _ hd)

/-- Marginal integration preserves the actual weak derivative. Integrability
of both product fields is required and is the hypothesis used by Fubini. -/
theorem periodic_interval_weak_marginal {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] (L : ℝ)
    (p D : ℝ × Y → ℝ)
    (hp : Integrable p ((volume.restrict (Icc 0 L)).prod ν))
    (hD : Integrable D ((volume.restrict (Icc 0 L)).prod ν))
    (hw : ∀ᵐ y ∂ν,HasPeriodicIntervalWeakDerivative L (fun x => p (x,y)) (fun x => D (x,y))) :
    HasPeriodicIntervalWeakDerivative L (fun x => ∫ y,p (x,y) ∂ν)
      (fun x => ∫ y,D (x,y) ∂ν) := by
  refine ⟨hp.integral_prod_left,hD.integral_prod_left,?_⟩
  intro G hG hper
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuous_deriv (by simp : (1:ℕ∞)≤∞)).continuousOn
  have hix : ∀ᵐ z : ℝ × Y ∂(volume.restrict (Icc 0 L)).prod ν,z.1∈Icc 0 L :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hiD := hD.mul_bdd (hG.continuous.measurable.comp measurable_fst).aestronglyMeasurable
    (hix.mono (fun z hz => hC z.1 hz))
  have hip := hp.mul_bdd ((hG.continuous_deriv (by simp : (1:ℕ∞)≤∞)).measurable.comp measurable_fst).aestronglyMeasurable
    (hix.mono (fun z hz => hB z.1 hz))
  have heD : (∫ x in Icc 0 L,(∫ y,D (x,y) ∂ν)*G x)=
      ∫ y,(∫ x in Icc 0 L,D (x,y)*G x) ∂ν := by
    simp_rw [← integral_mul_const]
    exact integral_integral_swap hiD
  have hep : (∫ x in Icc 0 L,(∫ y,p (x,y) ∂ν)*deriv G x)=
      ∫ y,(∫ x in Icc 0 L,p (x,y)*deriv G x) ∂ν := by
    simp_rw [← integral_mul_const]
    exact integral_integral_swap hip
  rw [heD,hep,← integral_neg]
  apply integral_congr_ae
  exact hw.mono (fun y hy => hy.2.2 G hG hper)

end
end LSV
