import LSV.WeakTorusEntropySlicing
import LSV.RootWeakLimit
import Mathlib.Analysis.Calculus.ContDiff.Bounds

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A genuine absolutely continuous representative on the closed fundamental
interval. The periodic trace follows from the mean of the weak derivative. -/
theorem weak_periodic_interval_ac_representative (p D : ℝ → ℝ) (L : ℝ)
    (hL : 0<L) (hp : IntegrableOn p (Icc 0 L)) (hD : IntegrableOn D (Icc 0 L))
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo 0 L →
      -(∫ y,p y*deriv (φ : ℝ → ℝ) y)=∫ y,D y*φ y)
    (hm : (∫ y in Icc 0 L,D y)=0) :
    ∃ P : ℝ → ℝ, p =ᵐ[volume.restrict (Icc 0 L)] P ∧
      AbsolutelyContinuousOnInterval P 0 L ∧ P L=P 0 ∧
      (∀ᵐ y ∂volume.restrict (Icc 0 L),HasDerivAt P (D y) y) := by
  obtain ⟨H,he,hi⟩ := weak_interval_representative_increments p D 0 L hL hp hD hw
  let m := L/2
  have hm0 : m∈Ioo 0 L := by dsimp [m]; constructor <;> linarith
  have hDi : IntervalIntegrable D volume 0 L :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hL.le).mpr hD
  have hsub (x : ℝ) (hx : x∈Icc 0 L) : uIcc m x⊆uIcc 0 L := by
    rw [uIcc_of_le hL.le]
    exact uIcc_subset_Icc ⟨hm0.1.le,hm0.2.le⟩ hx
  let P := fun y => H m+∫ x in m..y,D x
  have heP : ∀ y∈Ioo 0 L,H y=P y := by
    intro y hy
    rcases le_total m y with hmy | hym
    · have hh := hi m hm0 y hy hmy
      dsimp [P]; linarith
    · have hh := hi y hy m hm0 hym
      rw [intervalIntegral.integral_symm m y] at hh
      dsimp [P]; linarith
  have hmem : ∀ᵐ y ∂volume.restrict (Ioo (0:ℝ) L),y∈Ioo 0 L :=
    ae_restrict_mem measurableSet_Ioo
  have hecc : p =ᵐ[volume.restrict (Icc 0 L)] P := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [he,hmem] with y hy hym
    exact hy.trans (heP y hym)
  have hmac : m∈uIcc 0 L := by rw [uIcc_of_le hL.le]; exact Ioo_subset_Icc_self hm0
  have hAC : AbsolutelyContinuousOnInterval P 0 L :=
    (show ContDiff ℝ 1 (fun _ : ℝ => H m) from contDiff_const).contDiffOn.absolutelyContinuousOnInterval.add
      (hDi.absolutelyContinuousOnInterval_intervalIntegral hmac)
  refine ⟨P,hecc,hAC,?_,?_⟩
  · have heint := intervalIntegral.integral_interval_sub_left
      (hDi.mono_set (hsub L ⟨hL.le,le_rfl⟩)) (hDi.mono_set (hsub 0 ⟨le_rfl,hL.le⟩))
    rw [intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc,hm] at heint
    dsimp [P]; linarith
  · have hh := ae_restrict_of_ae (s:=Icc 0 L) hDi.ae_hasDerivAt_integral
    filter_upwards [hh,ae_restrict_mem measurableSet_Icc] with y hy hym
    exact (hy (by simpa only [uIcc_of_le hL.le] using hym) m hmac).const_add (H m)

/-- Nonnegativity of the continuous representative is derived from the
nonnegative density, including the two endpoint traces. -/
theorem continuous_interval_nonnegative_of_ae (P : ℝ → ℝ) (L : ℝ) (hL : 0<L)
    (hP : ContinuousOn P (Icc 0 L))
    (hp : ∀ᵐ y ∂volume.restrict (Icc 0 L),0≤P y) :
    ∀ y∈Icc 0 L,0≤P y := by
  have he : (fun y => max (P y) 0)=ᵐ[volume.restrict (Icc 0 L)] P :=
    hp.mono (fun y hy => max_eq_left hy)
  have hh := Measure.eqOn_Icc_of_ae_eq volume (ne_of_lt hL) he
    (fun y hy => (hP y hy).max continuousWithinAt_const) hP
  intro y hy
  rw [← hh hy]
  exact le_max_right _ _

/-- Positive regularization may be composed with the derived AC
representative without a positive lower bound on the density. -/
theorem regularizedRoot_comp_interval_ac (P : ℝ → ℝ) (L α ε : ℝ)
    (hL : 0<L) (hP : AbsolutelyContinuousOnInterval P 0 L)
    (hp : ∀ y∈Icc 0 L,0≤P y) (hε : 0<ε) :
    AbsolutelyContinuousOnInterval (fun y => regularizedRoot α ε (P y)) 0 L := by
  have hc : ContinuousOn P (Icc 0 L) := by simpa only [uIcc_of_le hL.le] using hP.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  have hmap : MapsTo P (uIcc 0 L) (Icc 0 M) := by
    intro y hy
    rw [uIcc_of_le hL.le] at hy
    exact ⟨hp y hy,hM (mem_image_of_mem P hy)⟩
  have hF : ContDiffOn ℝ 1 (regularizedRoot α ε) (Icc 0 M) := by
    unfold regularizedRoot
    exact ((contDiffOn_id.add contDiffOn_const).rpow_const_of_ne
      (fun z hz => ne_of_gt (by dsimp; linarith [hz.1]))).sub contDiffOn_const
  obtain ⟨C,hC⟩ := hF.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 M) isCompact_Icc
  exact hC.comp_absolutelyContinuousOnInterval hmap hP

/-- Periodic integration by parts for the regularized root, derived from the
original weak derivative. No smoothness of p and no root derivative is assumed. -/
theorem weak_periodic_interval_regularized_root (p D : ℝ → ℝ) (L α ε : ℝ)
    (hL : 0<L) (hp : IntegrableOn p (Icc 0 L)) (hD : IntegrableOn D (Icc 0 L))
    (hp0 : ∀ᵐ y ∂volume.restrict (Icc 0 L),0≤p y)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo 0 L →
      -(∫ y,p y*deriv (φ : ℝ → ℝ) y)=∫ y,D y*φ y)
    (hm : (∫ y in Icc 0 L,D y)=0) (hε : 0<ε)
    (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hper : G L=G 0) :
    (∫ y in Icc 0 L,regularizedRootGradient α ε (p y) (D y)*G y)=
      -(∫ y in Icc 0 L,regularizedRoot α ε (p y)*deriv G y) := by
  obtain ⟨P,he,hAC,htrace,hd⟩ := weak_periodic_interval_ac_representative p D L hL hp hD hw hm
  have hPcont : ContinuousOn P (Icc 0 L) := by
    simpa only [uIcc_of_le hL.le] using hAC.continuousOn
  have hPpos := continuous_interval_nonnegative_of_ae P L hL hPcont (by
    filter_upwards [he,hp0] with y hy hz
    simpa only [← hy] using hz)
  have hR := regularizedRoot_comp_interval_ac P L α ε hL hAC hPpos hε
  have hGa : AbsolutelyContinuousOnInterval G 0 L :=
    (hG.of_le (by simp : (1:ℕ∞)≤∞)).contDiffOn.absolutelyContinuousOnInterval
  have hi := hR.integral_mul_deriv_eq_deriv_mul hGa
  rw [htrace,hper,sub_self,zero_sub] at hi
  have he0 : (∫ y in 0..L,regularizedRoot α ε (P y)*deriv G y)=
      ∫ y in Icc 0 L,regularizedRoot α ε (p y)*deriv G y := by
    rw [intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    exact he.mono (fun y hy => by dsimp only; rw [hy])
  have he1 : (∫ y in 0..L,deriv (fun z => regularizedRoot α ε (P z)) y*G y)=
      ∫ y in Icc 0 L,regularizedRootGradient α ε (p y) (D y)*G y := by
    rw [intervalIntegral.integral_of_le hL.le,← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [he,hd,ae_restrict_mem measurableSet_Icc] with y hy hdy hym
    have hchain := (regularizedRoot_hasDerivAt α ε (P y) (hPpos y hym) hε).comp y hdy
    change deriv (regularizedRoot α ε ∘ P) y*G y=_
    rw [hchain.deriv]
    simp only [Function.comp_def,regularizedRootGradient,hy]
  rw [he0,he1] at hi
  linarith

/-- The singular root chain rule on the factor circle. Its regularized
identities, including the periodic boundary cancellation, have been proved. -/
theorem weak_periodic_interval_root_chain (p D : ℝ → ℝ) (L α : ℝ)
    (hL : 0<L) (hp : IntegrableOn p (Icc 0 L)) (hD : IntegrableOn D (Icc 0 L))
    (hp0 : ∀ᵐ y ∂volume.restrict (Icc 0 L),0≤p y)
    (hzero : ∀ᵐ y ∂volume.restrict (Icc 0 L),p y=0 → D y=0)
    (hw : ∀ φ : scalarCompactTests, tsupport (φ : ℝ → ℝ)⊆Ioo 0 L →
      -(∫ y,p y*deriv (φ : ℝ → ℝ) y)=∫ y,D y*φ y)
    (hm : (∫ y in Icc 0 L,D y)=0) (hα : 0<α) (hα1 : α<1)
    (hgrad : IntegrableOn (fun y => rootGradient α (p y) (D y)) (Icc 0 L))
    (G : ℝ → ℝ) (hG : ContDiff ℝ ∞ G) (hper : G L=G 0) :
    (∫ y in Icc 0 L,rootGradient α (p y) (D y)*G y)=
      -(∫ y in Icc 0 L,(p y)^α*deriv G y) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.continuous.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hG.continuous_deriv (by simp : (1:ℕ∞)≤∞)).continuousOn
  let ε : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have he0 : ∀ n,0<ε n := fun n => by dsimp [ε]; positivity
  have he1 : ∀ n,ε n≤1 := fun n => by
    dsimp [ε]
    rw [div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  apply regularized_root_test_limit p D G (deriv G) α hp hD.aestronglyMeasurable hp0 hzero
    hα hα1 hgrad hG.continuous.aestronglyMeasurable
    (hG.continuous_deriv (by simp : (1:ℕ∞)≤∞)).aestronglyMeasurable
    (max C 0) (max B 0) (le_max_right _ _) (le_max_right _ _)
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => (hC y hy).trans (le_max_left _ _)))
    ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => (hB y hy).trans (le_max_left _ _)))
    ε he0 he1 he
  intro n
  exact weak_periodic_interval_regularized_root p D L α (ε n) hL hp hD hp0 hw hm (he0 n) G hG hper

/-- The fibre derivative of a genuine spacetime test agrees with its full
Frechet derivative in the factor direction. -/
theorem periodic_factor_test_fibre_derivative {Lx Ly : ℝ}
    (φ : periodicSpaceTimeTests Lx Ly) (t x y : ℝ) :
    deriv (fun z => φ (t,(x,z))) y=
      periodicTimeTestDerivative Lx Ly (0,1) φ (t,(x,y)) := by
  have he : HasDerivAt (fun z : ℝ => (t,(x,z))) (0,(0,1)) y :=
    (hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hh := (φ.property.1.differentiable (by simp) (t,(x,y))).hasFDerivAt.comp_hasDerivAt y he
  exact hh.deriv

/-- Periodic weak root composition for every spacetime test, obtained from
slicing, one-dimensional absolute continuity, and Fubini. -/
theorem periodic_factor_root_chain (T Lx Ly : ℝ) (hLx : 0<Lx) (hLy : 0<Ly)
    (p D : ℝ × (ℝ × ℝ) → ℝ) (α : ℝ)
    (hw : HasPeriodicSpaceTimeWeakDerivative T Lx Ly p D (0,1))
    (hp0 : ∀ᵐ w ∂activeRectMeasure T Lx Ly,0≤p w)
    (hzero : ∀ᵐ w ∂activeRectMeasure T Lx Ly,p w=0 → D w=0)
    (hα : 0<α) (hα1 : α<1)
    (hgrad : Integrable (fun w => rootGradient α (p w) (D w))
      (activeRectMeasure T Lx Ly)) :
    HasPeriodicSpaceTimeWeakDerivative T Lx Ly (fun w => (p w)^α)
      (fun w => rootGradient α (p w) (D w)) (0,1) := by
  have hr := integrable_density_root p α hw.1 hp0 hα.le hα1.le
  refine ⟨hr,hgrad,?_⟩
  intro φ
  have hm := measurePreserving_prodAssoc (activeTimeMeasure T)
    (volume.restrict (Icc 0 Lx)) (volume.restrict (Icc 0 Ly))
  have hp' := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.1
  have hD' := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hw.2.1
  have hg' := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hgrad
  have hp0' := hm.quasiMeasurePreserving.ae hp0
  have hz' := hm.quasiMeasurePreserving.ae hzero
  have hf := periodic_factor_weak_fibres T Lx Ly hLx hLy p D hw
  have hmean := periodic_factor_weak_fibre_at T Lx Ly hLx p D hw (fun _ => 1)
    contDiff_const (fun _ => rfl)
  simp only [deriv_const,mul_zero,integral_zero,neg_zero,mul_one] at hmean
  have hiG := periodicTimeTest_product_integrable T Lx Ly _ hgrad
    (φ : ℝ × (ℝ × ℝ) → ℝ) φ.property.1.continuous
  have hiR := periodicTimeTest_product_integrable T Lx Ly _ hr
    (periodicTimeTestDerivative Lx Ly (0,1) φ) (periodicTimeTest_derivative_continuous φ (0,1))
  have hiGj := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hiG
  have hiRj := (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mpr hiR
  dsimp only
  unfold activeRectMeasure rectangleMeasure
  rw [← hm.integral_comp' (fun w => rootGradient α (p w) (D w)*φ w),
      ← hm.integral_comp' (fun w => (p w)^α*periodicTimeTestDerivative Lx Ly (0,1) φ w)]
  have eGj := integral_prod _ hiGj
  have eRj := integral_prod _ hiRj
  dsimp only [Function.comp_def] at eGj eRj
  rw [eGj,eRj,← integral_neg]
  apply integral_congr_ae
  filter_upwards [hp'.prod_right_ae,hD'.prod_right_ae,hg'.prod_right_ae,
    Measure.ae_ae_of_ae_prod hp0',Measure.ae_ae_of_ae_prod hz',hf,hmean]
    with tx hpt hDt hgt hpos hz hft hmt
  have htest : ContDiff ℝ ∞ (fun y => φ (tx.1,(tx.2,y))) :=
    φ.property.1.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have htper : φ (tx.1,(tx.2,Ly))=φ (tx.1,(tx.2,0)) := by
    simpa only [zero_add] using (φ.property.2 tx.1).2 tx.2 0
  have hh := weak_periodic_interval_root_chain
    (fun y => p (tx.1,(tx.2,y))) (fun y => D (tx.1,(tx.2,y))) Ly α hLy
    hpt hDt hpos hz hft hmt.symm hα hα1 hgt
    (fun y => φ (tx.1,(tx.2,y))) htest htper
  change (∫ y in Icc 0 Ly,rootGradient α (p (tx.1,(tx.2,y))) (D (tx.1,(tx.2,y)))*φ (tx.1,(tx.2,y)))=
    -(∫ y in Icc 0 Ly,(p (tx.1,(tx.2,y)))^α*periodicTimeTestDerivative Lx Ly (0,1) φ (tx.1,(tx.2,y)))
  simpa only [periodic_factor_test_fibre_derivative] using hh

end
end LSV
