import LSV.ScalarCompactOccupationRecovery

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarPeriodicKernel
variable {L : ℝ}

/-- The actual coefficient commutator tends to zero in L1 on a fixed circle. -/
theorem compact_commutator_L1_bound (P : ScalarPeriodicKernel L) (hL : 0<L)
    (B : NNReal) (hP : LipschitzWith B P.value) (δ : ℝ) (hδ : 0<δ) (hsmall : δ<L/2)
    (μ : ProbabilityMeasure UnitAddCircle) (p : C(UnitAddCircle,ℝ))
    (hp : ∀ z, p z=P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) :
    let K := scalarCompactKernel L δ hL hδ
    (∫ x in Icc 0 L, |K.weightedAverage μ p x-P.value x*K.average μ x|)≤
      (B:ℝ)*δ := by
  let K := scalarCompactKernel L δ hL hδ
  let H : ℝ × UnitAddCircle → ℝ := fun w => (p w.2-P.value w.1)*K.circleTest w.1 w.2
  have hH : Continuous H := ((p.continuous.comp continuous_snd).sub
    (P.smooth.continuous.comp continuous_fst)).mul K.circleTest_joint_continuous
  obtain ⟨CP,hCP0,hCP⟩ := P.bounded hL
  obtain ⟨CK,hCK0,hCK⟩ := K.bounded hL
  have hb (w : ℝ × UnitAddCircle) : ‖H w‖≤(‖p‖+CP)*CK := by
    change ‖(p w.2-P.value w.1)*K.circleTest w.1 w.2‖≤_
    rw [norm_mul]
    apply mul_le_mul ((norm_sub_le _ _).trans (add_le_add (p.norm_coe_le_norm w.2)
      (by simpa only [Real.norm_eq_abs] using hCP w.1)))
      (by simpa only [K.circleTest_rep,Real.norm_eq_abs] using hCK (w.1-L*(AddCircle.equivIco (1:ℝ) 0 w.2 : ℝ)))
      (norm_nonneg _) (by positivity)
  have hi : Integrable H ((volume.restrict (Icc 0 L)).prod (μ : Measure UnitAddCircle)) :=
    (integrable_const _).mono' hH.aestronglyMeasurable (ae_of_all _ hb)
  have heq (x : ℝ) : K.weightedAverage μ p x-P.value x*K.average μ x=
      ∫ z, H (x,z) ∂(μ : Measure UnitAddCircle) := by
    have i1 : Integrable (fun z => p z*K.circleTest x z) (μ : Measure UnitAddCircle) :=
      (p.continuous.mul (K.circleTest x).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have i2 : Integrable (fun z => P.value x*K.circleTest x z) (μ : Measure UnitAddCircle) :=
      ((K.circleTest x).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _
    unfold weightedAverage average
    rw [← integral_const_mul,← integral_sub i1 i2]
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by dsimp [H]; ring)
  change (∫ x in Icc 0 L, |K.weightedAverage μ p x-P.value x*K.average μ x|)≤_
  simp_rw [heq,← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in Icc 0 L, ∫ z, ‖H (x,z)‖ ∂(μ : Measure UnitAddCircle) :=
      integral_mono_ae hi.integral_prod_left.norm hi.norm.integral_prod_left
        (ae_of_all _ (fun x => norm_integral_le_integral_norm _))
    _ = ∫ z, (∫ x in Icc 0 L, ‖H (x,z)‖) ∂(μ : Measure UnitAddCircle) :=
      integral_integral_swap hi.norm
    _ ≤ ∫ _z, (B:ℝ)*δ ∂(μ : Measure UnitAddCircle) := by
      apply integral_mono_ae hi.norm.integral_prod_right (integrable_const _)
      refine ae_of_all _ (fun z => ?_)
      have heH : (fun x => ‖H (x,z)‖)=(fun x =>
          |P.value (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))-P.value x| *
            (scalarCompactKernel L δ hL hδ).value (x-L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))) := by
        funext x
        dsimp only [H]
        rw [Real.norm_eq_abs,abs_mul,hp,K.circleTest_rep]
        rw [abs_of_nonneg (scalarCompactKernel_nonnegative L δ hL hδ _)]
      dsimp only
      rw [heH]
      simpa only [abs_sub_comm] using P.compact_oscillation_bound hL B hP δ hδ hsmall
        (L*(AddCircle.equivIco (1:ℝ) 0 z : ℝ))
    _ = _ := by simp


end ScalarPeriodicKernel

namespace SmoothPeriodicScalarInput

theorem compact_commutator_test_bound (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    (hp : ∀ t, Function.Periodic (fun x => F (t,x)) d.L) :
    ∃ C : ℝ, 0≤C ∧ ∀ δ (hδ : 0<δ), δ<d.L/2 →
      |∫ tx, d.smoothingCommutator (scalarCompactKernel d.L δ d.hL hδ) tx.1 tx.2*F tx
        ∂d.scalarOccupationBase|≤C*δ := by
  obtain ⟨B,hB⟩ := smooth_periodic_cylinder_lipschitz d.T d.L d.hL d.a d.smooth_a d.periodic_a
  obtain ⟨D,hD,hDF⟩ := periodic_cylinder_abs_bound d.T d.L d.hL F hF hp
  refine ⟨d.T*(B:ℝ)*D,mul_nonneg (mul_nonneg d.hT.le B.coe_nonneg) hD,?_⟩
  intro δ hδ hs
  let K := scalarCompactKernel d.L δ d.hL hδ
  let E := fun tx : ℝ × ℝ => d.smoothingCommutator K tx.1 tx.2
  have hE : Continuous E := (d.smoothedFlux_joint_continuous K).sub
    (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K))
  have hb (t : ℝ) (ht : t∈Icc 0 d.T) : (∫ x in Icc 0 d.L, |E (t,x)|)≤(B:ℝ)*δ := by
    let P : ScalarPeriodicKernel d.L := ⟨fun x => d.a (t,x),
      d.smooth_a.comp (contDiff_const.prodMk contDiff_id),d.periodic_a t⟩
    exact P.compact_commutator_L1_bound d.hL B (hB t ht) δ hδ hs
      (d.weakLaw t) (d.circleCoefficient t) (d.circleCoefficient_rep t)
  have hslice (t : ℝ) (ht : t∈Icc 0 d.T) :
      (∫ x in Icc 0 d.L, ‖E (t,x)*F (t,x)‖)≤D*((B:ℝ)*δ) := by
    have i1 : Integrable (fun x => ‖E (t,x)*F (t,x)‖) (volume.restrict (Icc 0 d.L)) :=
      (((hE.mul hF).comp (continuous_const.prodMk continuous_id)).norm).integrableOn_Icc
    have i2 : Integrable (fun x => D*|E (t,x)|) (volume.restrict (Icc 0 d.L)) :=
      (continuous_const.mul ((hE.comp (continuous_const.prodMk continuous_id)).abs)).integrableOn_Icc
    calc
      _ ≤ ∫ x in Icc 0 d.L, D*|E (t,x)| := integral_mono_ae i1 i2 (ae_of_all _ (fun x => by
        dsimp only
        rw [Real.norm_eq_abs,abs_mul]
        nlinarith [mul_le_mul_of_nonneg_left (hDF t ht x) (abs_nonneg (E (t,x)))]))
      _ = D*(∫ x in Icc 0 d.L, |E (t,x)|) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb t ht) hD
  have hi : Integrable (fun tx => E tx*F tx) d.scalarOccupationBase :=
    continuous_rect_integrable d.T d.L (fun t x => E (t,x)*F (t,x)) (hE.mul hF)
  change |∫ tx, E tx*F tx ∂d.scalarOccupationBase|≤_
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ tx, ‖E tx*F tx‖ ∂d.scalarOccupationBase := norm_integral_le_integral_norm _
    _ = ∫ t in Icc 0 d.T, ∫ x in Icc 0 d.L, ‖E (t,x)*F (t,x)‖ := integral_prod _ hi.norm
    _ ≤ ∫ _t in Icc 0 d.T, D*((B:ℝ)*δ) := integral_mono_ae hi.norm.integral_prod_left
      (integrable_const _) ((ae_restrict_mem measurableSet_Icc).mono (fun t ht => hslice t ht))
    _ = _ := by simp [Real.volume_Icc,ENNReal.toReal_ofReal d.hT.le,max_eq_left d.hT.le]; ring

theorem compact_flux_test_integral_tendsto (d : SmoothPeriodicScalarInput)
    (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hp : ∀ t, Function.Periodic (fun x => F (t,x)) d.L) :
    Tendsto (fun n => ∫ tx,
      d.smoothedFlux (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*F tx ∂d.scalarOccupationBase)
      atTop (𝓝 (∫ tx, (d.a tx*d.weakDensity tx)*F tx ∂d.scalarOccupationBase)) := by
  obtain ⟨C,_,hC⟩ := d.compact_commutator_test_bound F hF.continuous hp
  have he : Tendsto (fun n => ∫ tx,
      d.smoothingCommutator (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*F tx ∂d.scalarOccupationBase)
      atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      simpa only [Real.norm_eq_abs] using hC _ (scalarSmoothingRadius_pos d.hL n)
        (scalarSmoothingRadius_small d.hL n))
    simpa using (tendsto_const_nhds (x := C)).mul (scalarSmoothingRadius_tendsto d.L)
  have hq := d.compact_test_integral_tendsto (fun tx => d.a tx*F tx) (d.smooth_a.mul hF)
    (fun t => (d.periodic_a t).mul (hp t))
  have hs := hq.add he
  simp only [add_zero] at hs
  have hsplit (n : ℕ) :
      (∫ tx, d.smoothedFlux (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*F tx ∂d.scalarOccupationBase)=
      (∫ tx, d.smoothedDensity (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*(d.a tx*F tx) ∂d.scalarOccupationBase)+
      (∫ tx, d.smoothingCommutator (scalarCompactKernel d.L (scalarSmoothingRadius d.L n)
        d.hL (scalarSmoothingRadius_pos d.hL n)) tx.1 tx.2*F tx ∂d.scalarOccupationBase) := by
    let K := scalarCompactKernel d.L (scalarSmoothingRadius d.L n) d.hL (scalarSmoothingRadius_pos d.hL n)
    have i1 : Integrable (fun tx => d.smoothedDensity K tx.1 tx.2*(d.a tx*F tx)) d.scalarOccupationBase :=
      continuous_rect_integrable d.T d.L (fun t x => d.smoothedDensity K t x*(d.a (t,x)*F (t,x)))
        ((d.smoothedDensity_joint_continuous K).mul (d.smooth_a.continuous.mul hF.continuous))
    have i2 : Integrable (fun tx => d.smoothingCommutator K tx.1 tx.2*F tx) d.scalarOccupationBase :=
      continuous_rect_integrable d.T d.L (fun t x => d.smoothingCommutator K t x*F (t,x)) (((d.smoothedFlux_joint_continuous K).sub
        (d.smooth_a.continuous.mul (d.smoothedDensity_joint_continuous K))).mul hF.continuous)
    rw [← integral_add i1 i2]
    apply integral_congr_ae
    exact ae_of_all _ (fun tx => by dsimp [smoothingCommutator]; ring)
  simp_rw [hsplit]
  convert hs using 2
  apply integral_congr_ae
  exact ae_of_all _ (fun tx => by ring)

end SmoothPeriodicScalarInput
end
end LSV
