import LSV.WeakTorusEntropyLocalization
import LSV.ScalarPeriodicWeakDerivative

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Separated factor tests with arbitrary smooth time-price dependence. -/
def weakFactorTensorTest (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : ∀ t,Function.Periodic (fun x => F (t,x)) Lx)
    (hpG : Function.Periodic G Ly) : periodicSpaceTimeTests Lx Ly :=
  ⟨fun w => F (w.1,w.2.1)*G w.2.2,
    (hF.comp (contDiff_fst.prodMk contDiff_snd.fst)).mul (hG.comp contDiff_snd.snd),
    fun t => ⟨fun y x => congrArg (fun z => z*G y) (hpF t x),
      fun x y => congrArg (fun z => F (t,x)*z) (hpG y)⟩⟩

theorem weakFactorTensorTest_derivative (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : ∀ t,Function.Periodic (fun x => F (t,x)) Lx)
    (hpG : Function.Periodic G Ly) (w : ℝ × (ℝ × ℝ)) :
    periodicTimeTestDerivative Lx Ly (0,1) (weakFactorTensorTest Lx Ly F G hF hG hpF hpG) w=
      F (w.1,w.2.1)*deriv G w.2.2 := by
  let A : (ℝ × (ℝ × ℝ)) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  let B : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hf := (hF.differentiable (by simp) (w.1,w.2.1)).hasFDerivAt.comp w A.hasFDerivAt
  have hg := (hG.differentiable (by simp) w.2.2).hasDerivAt.hasFDerivAt.comp w B.hasFDerivAt
  have he := congrArg (fun C : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ => C (0,(0,1))) (hf.mul hg).fderiv
  change fderiv ℝ (fun w => F (w.1,w.2.1)*G w.2.2) w (0,(0,1))=_
  have hz : (fderiv ℝ F (w.1,w.2.1)) (0,0)=0 := map_zero _
  simpa [A,B,Function.comp_def,Pi.mul_def,ContinuousLinearMap.comp_apply,hz] using he

/-- The product association is used explicitly, so the conditional fibre is
that of the very same spacetime density. -/
theorem factor_fibre_pairing_integrable (T Lx Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly)) (G : ℝ → ℝ) (hG : Continuous G) :
    Integrable (fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly,p (tx.1,(tx.2,y))*G y)
      (activePriceMeasure T Lx) := by
  have hi := periodicTimeTest_product_integrable T Lx Ly p hp (fun w => G w.2.2)
    (hG.comp continuous_snd.snd)
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hj := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hi
  exact hj.integral_prod_left

theorem factor_fibre_pairing_test_integral (T Lx Ly : ℝ) (p : ℝ × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (activeRectMeasure T Lx Ly))
    (F : ℝ × ℝ → ℝ) (G : ℝ → ℝ) (hF : Continuous F) (hG : Continuous G) :
    (∫ tx,F tx*(∫ y in Icc 0 Ly,p (tx.1,(tx.2,y))*G y) ∂activePriceMeasure T Lx)=
      ∫ w,p w*(F (w.1,w.2.1)*G w.2.2) ∂activeRectMeasure T Lx Ly := by
  have hi := periodicTimeTest_product_integrable T Lx Ly p hp
    (fun w => F (w.1,w.2.1)*G w.2.2)
    ((hF.comp (continuous_fst.prodMk continuous_snd.fst)).mul (hG.comp continuous_snd.snd))
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hj := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hi
  unfold activeRectMeasure rectangleMeasure
  rw [← hm.integral_comp' (fun w => p w*(F (w.1,w.2.1)*G w.2.2))]
  change _ = ∫ u, p (u.1.1,(u.1.2,u.2))*(F u.1*G u.2)
    ∂(activePriceMeasure T Lx).prod (volume.restrict (Icc 0 Ly))
  rw [integral_prod _ (show Integrable (fun u : (ℝ × ℝ) × ℝ =>
    p (u.1.1,(u.1.2,u.2))*(F u.1*G u.2))
    ((activePriceMeasure T Lx).prod (volume.restrict (Icc 0 Ly))) from hj)]
  apply integral_congr_ae
  refine ae_of_all _ (fun tx => ?_)
  dsimp only
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp; ring)

/-- Smooth tests periodic in the price variable separate L1 functions on the
active time-price cell. Only boundary sets of Lebesgue measure zero are removed. -/
theorem periodic_price_pairings_separate (T L : ℝ) (hL : 0<L)
    (H : ℝ × ℝ → ℝ) (hH : Integrable H (activePriceMeasure T L))
    (hw : ∀ F : ℝ × ℝ → ℝ,ContDiff ℝ ∞ F →
      (∀ t,Function.Periodic (fun x => F (t,x)) L) →
      (∫ tx,F tx*H tx ∂activePriceMeasure T L)=0) :
    ∀ᵐ tx ∂activePriceMeasure T L,H tx=0 := by
  let U : Set (ℝ × ℝ) := {tx | tx.2∈Ioo 0 L}
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_snd
  have he := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hH.locallyIntegrable.locallyIntegrableOn U) (fun β hβ hk hs => ?_)
  · have hm : ∀ᵐ tx ∂activePriceMeasure T L,tx∈U := by
      have hi : ∀ᵐ x ∂volume.restrict (Icc (0:ℝ) L),x∈Ioo 0 L := by
        rw [← restrict_Ioo_eq_restrict_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      exact Measure.quasiMeasurePreserving_snd.ae hi
    exact (he.and hm).mono (fun _ h => h.1 h.2)
  · obtain ⟨F,hF,hper,heq⟩ := smooth_periodic_coordinate_extension β hβ hk
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (0,1) rfl L hL hs
    have hp : ∀ t,Function.Periodic (fun x => F (t,x)) L := by
      intro t x
      simpa using hper (t,x)
    have hsame : (fun tx => β tx*H tx)=ᵐ[activePriceMeasure T L] (fun tx => F tx*H tx) := by
      have hm : ∀ᵐ tx ∂activePriceMeasure T L,tx.2∈Icc 0 L :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
      filter_upwards [hm] with tx htx
      rw [(heq tx htx).eq_of_nhds]
    simpa only [smul_eq_mul] using (integral_congr_ae hsame).trans (hw F hF hp)

/-- Every fixed smooth periodic factor test satisfies its fibre identity for
almost every time-price point, obtained from the genuine spacetime derivative. -/
theorem periodic_factor_weak_fibre_at (T Lx Ly : ℝ) (hLx : 0<Lx)
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1))
    (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hpG : Function.Periodic G Ly) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      -(∫ y in Icc 0 Ly,p (tx.1,(tx.2,y))*deriv G y)=
        ∫ y in Icc 0 Ly,D (tx.1,(tx.2,y))*G y := by
  let A := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly,D (tx.1,(tx.2,y))*G y
  let B := fun tx : ℝ × ℝ => ∫ y in Icc 0 Ly,p (tx.1,(tx.2,y))*deriv G y
  have hiA : Integrable A (activePriceMeasure T Lx) :=
    factor_fibre_pairing_integrable T Lx Ly D hw.2.1 G hG.continuous
  have hiB : Integrable B (activePriceMeasure T Lx) :=
    factor_fibre_pairing_integrable T Lx Ly p hw.1 (deriv G) (hG.continuous_deriv (by simp))
  have he := periodic_price_pairings_separate T Lx hLx (fun tx => A tx+B tx) (hiA.add hiB) (by
    intro F hF hpF
    have hiFA := scalar_periodic_product_integrable T Lx A F hiA hF.continuous
    have hiFB := scalar_periodic_product_integrable T Lx B F hiB hF.continuous
    simp_rw [mul_add]
    rw [integral_add (by simpa only [mul_comm] using hiFA) (by simpa only [mul_comm] using hiFB)]
    rw [factor_fibre_pairing_test_integral T Lx Ly D hw.2.1 F G hF.continuous hG.continuous,
      factor_fibre_pairing_test_integral T Lx Ly p hw.1 F (deriv G) hF.continuous (hG.continuous_deriv (by simp))]
    have hh := hw.2.2 (weakFactorTensorTest Lx Ly F G hF hG hpF hpG)
    simp only [weakFactorTensorTest_derivative] at hh
    exact (eq_neg_iff_add_eq_zero.mp hh))
  filter_upwards [he] with tx htx
  dsimp [A,B] at htx
  linarith

/-- A compact test strictly inside the factor cell is first extended
periodically; no value or derivative is imposed on the limiting density. -/
theorem weak_factor_fibre_at (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1))
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ)⊆Ioo 0 Ly) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,
      -(∫ y,p (tx.1,(tx.2,y))*deriv (φ : ℝ → ℝ) y)=
        ∫ y,D (tx.1,(tx.2,y))*φ y := by
  obtain ⟨G,hG,hper,heq⟩ := smooth_periodic_coordinate_extension
    (φ : ℝ → ℝ) φ.property.1 φ.property.2 (ContinuousLinearMap.id ℝ ℝ)
    1 rfl Ly hLy hs
  have hpG : Function.Periodic G Ly := by
    intro y
    simpa using hper y
  have he := periodic_factor_weak_fibre_at T Lx Ly hLx p D hw G hG hpG
  have he0 (u : ℝ → ℝ) : (∫ y in Icc 0 Ly,u y*G y)=∫ y,u y*φ y := by
    calc
      _ = ∫ y in Icc 0 Ly,u y*φ y := setIntegral_congr_fun measurableSet_Icc (fun y hy => by
        rw [(heq y hy).eq_of_nhds])
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        have hz : φ y=0 := image_eq_zero_of_notMem_tsupport
          (fun h => hy (Ioo_subset_Icc_self (hs h)))
        simp [hz])
  have he1 (u : ℝ → ℝ) :
      (∫ y in Icc 0 Ly,u y*deriv G y)=∫ y,u y*deriv (φ : ℝ → ℝ) y := by
    calc
      _ = ∫ y in Icc 0 Ly,u y*deriv (φ : ℝ → ℝ) y :=
        setIntegral_congr_fun measurableSet_Icc (fun y hy => by rw [(heq y hy).deriv_eq])
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [deriv_of_notMem_tsupport (fun h => hy (Ioo_subset_Icc_self (hs h))),mul_zero])
  filter_upwards [he] with tx htx
  rw [he1,he0] at htx
  exact htx

/-- Slicing of the actual periodic spacetime weak derivative, with one common
exceptional set for every factor test. All fibre identities are conclusions. -/
theorem periodic_factor_weak_fibres (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1)) :
    ∀ᵐ tx ∂activePriceMeasure T Lx,∀ φ : scalarCompactTests,
      tsupport (φ : ℝ → ℝ)⊆Ioo 0 Ly →
      -(∫ y,p (tx.1,(tx.2,y))*deriv (φ : ℝ → ℝ) y)=
        ∫ y,D (tx.1,(tx.2,y))*φ y := by
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hp := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.1
  have hD := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.2.1
  exact weak_fibre_tests_common_ae
    (fun w : (ℝ × ℝ) × ℝ => p (w.1.1,(w.1.2,w.2)))
    (fun w : (ℝ × ℝ) × ℝ => D (w.1.1,(w.1.2,w.2))) Ly hp hD
    (fun φ hs => weak_factor_fibre_at T Lx Ly hLx hLy p D hw φ hs)

end
end LSV
