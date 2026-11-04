import LSV.Classical.LocalizedGradientL1Budget
import LSV.Classical.WeakSpaceTimeMollification
import LSV.Classical.OriginalUniformRawL1
import LSV.Classical.CompactLawConvolution
import LSV.Classical.CenteredDensityTimewise

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Every fixed compact cutoff eventually lies strictly inside all centred
cells. The same index works for its first derivatives. -/
theorem compact_cutoff_eventually_interior (χ : ℝ×ℝ→ℝ)
    (hcχ : HasCompactSupport χ) :
    ∃ N : ℕ,∀ n : ℕ,N≤n→∀ z∈tsupport χ,
      z+(driftTorusRadius n,driftTorusRadius n)∈
        Ioo 0 (2*driftTorusRadius n) ×ˢ Ioo 0 (2*driftTorusRadius n) := by
  obtain ⟨R,hR,hr⟩:=hcχ.isBounded.exists_pos_norm_lt
  obtain ⟨N,hN⟩:=exists_nat_gt R
  refine ⟨N,?_⟩
  intro n hn z hz
  have hnn : (N:ℝ)≤n:=by exact_mod_cast hn
  have hRn : R<driftTorusRadius n:=by
    dsimp [driftTorusRadius]; have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith
  have hx : |z.1|<driftTorusRadius n:=
    (show |z.1|≤‖z‖ by simpa only [Real.norm_eq_abs] using norm_fst_le z).trans_lt
      ((hr z hz).trans hRn)
  have hy : |z.2|<driftTorusRadius n:=
    (show |z.2|≤‖z‖ by simpa only [Real.norm_eq_abs] using norm_snd_le z).trans_lt
      ((hr z hz).trans hRn)
  have hxx:=abs_lt.mp hx
  have hyy:=abs_lt.mp hy
  exact ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,⟨by dsimp;linarith,by dsimp;linarith⟩⟩

/-- Uniform quantitative approximation of the actual localized densities
by spatial convolution. Both weak derivatives are derived for the SAME
periodic family, and the original initial price has no moment assumption. -/
theorem periodicEntropyFamily_uniform_mollification_error
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T)
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) :
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    ∃ N : ℕ,∃ C : ℝ,0≤C ∧ ∀ n : ℕ,N≤n→
      let p:=(F.systems n).localizedCenteredDensity (F.limit n) χ
      Integrable p ((volume.restrict (Icc δ d.T)).prod volume) ∧
      ∀ m : ℕ,(∫ w,|spatialMollification m p w-p w|
        ∂(volume.restrict (Icc δ d.T)).prod volume)≤C/((m:ℝ)+1) := by
  intro F
  let G:=F.weakGradientFamily
  obtain ⟨C,hC,hraw⟩:=d.periodicEntropyFamily_uniform_raw_L1
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  obtain ⟨N,hN⟩:=compact_cutoff_eventually_interior χ hcχ
  obtain ⟨B,hB,hbχ,_,_⟩:=smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  have hdx : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z (1,0)):=
    (show ContDiff ℝ ∞ (fderiv ℝ χ) from hχ.fderiv_right (by simp)).clm_apply contDiff_const
  have hdy : ContDiff ℝ ∞ (fun z=>fderiv ℝ χ z (0,1)):=
    (show ContDiff ℝ ∞ (fderiv ℝ χ) from hχ.fderiv_right (by simp)).clm_apply contDiff_const
  obtain ⟨Bx,hBx,hbx,_,_⟩:=smooth_compact_spatial_bounded_lipschitz _ hdx (hcχ.fderiv_apply ℝ (1,0))
  obtain ⟨By,hBy,hby,_,_⟩:=smooth_compact_spatial_bounded_lipschitz _ hdy (hcχ.fderiv_apply ℝ (0,1))
  refine ⟨N,2*(2*B*C+(Bx+By)*(d.T-δ)),by positivity,?_⟩
  intro n hn
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let μ:=volume.restrict (Icc δ d.T)
  let p:=S.localizedCenteredDensity L χ
  let px:=S.localizedCenteredGradient L (G.price n) χ (1,0)
  let py:=S.localizedCenteredGradient L (F.dissipation n).Dy χ (0,1)
  have hsχ : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Ioo 0 g.initial.Lx ×ˢ Ioo 0 g.initial.Ly := by
    intro z hz
    change z+((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)∈
      Ioo 0 (2*driftTorusRadius n) ×ˢ Ioo 0 (2*driftTorusRadius n)
    simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using hN n hn z hz
  have hsc : ∀ z∈tsupport χ,z+(g.initial.Lx/2,g.initial.Ly/2)∈
      Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := fun z hz=>
    ⟨⟨(hsχ z hz).1.1.le,(hsχ z hz).1.2.le⟩,⟨(hsχ z hz).2.1.le,(hsχ z hz).2.2.le⟩⟩
  have hip : Integrable L.density (μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)):=
    (L1.integrable_coeFn L.density).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  obtain ⟨hix,hiy,hxb,hyb⟩:=hraw n
  have hpx:=centered_cutoff_gradient_spaceTime_L1 μ g.initial.Lx g.initial.Ly
    L.density (G.price n) hip hix χ hχ hcχ (1,0) B Bx hB hBx hbχ hbx hsc
  have hpy:=centered_cutoff_gradient_spaceTime_L1 μ g.initial.Lx g.initial.Ly
    L.density (F.dissipation n).Dy hip hiy χ hχ hcχ (0,1) B By hB hBy hbχ hby hsc
  have hm:=S.actual_density_time_slab_L1 (d.classicalScalarCurve_profile hT n lam hlam.le μ₀)
    L δ d.T hδ.le hδT.le le_rfl
  have hip' : Integrable p (μ.prod volume):=by
    exact ((S.centeredDensity_integrable_nonnegative L).1.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)).bdd_mul
        (hχ.continuous.measurable.comp measurable_snd).aestronglyMeasurable
        (ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs] using hbχ w.2))
  refine ⟨hip',?_⟩
  intro m
  have hsub : Icc δ d.T⊆Ioc 0 d.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hle : μ≤activeTimeMeasure d.T:=Measure.restrict_mono_set (μ:=volume) hsub
  have hwx:=(S.actual_centered_cutoff_price_derivative_timewise L (G.price n)
    (G.weak_price n) χ hχ hcχ hsχ).filter_mono (ae_mono hle)
  have hwy:=(S.actual_centered_cutoff_factor_derivative_timewise L (F.dissipation n).Dy
    (F.dissipation n).wy χ hχ hcχ hsχ).filter_mono (ae_mono hle)
  have hw : ∀ᵐ t ∂μ,
      (∀ φ : smoothCompactTests,(∫ z,px (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (1,0) φ z ∂volume)) ∧
      (∀ φ : smoothCompactTests,(∫ z,py (t,z)*φ z ∂volume)=
        -(∫ z,p (t,z)*smoothTestDerivative (0,1) φ z ∂volume)) := by
    filter_upwards [hwx,hwy] with t hx hy
    exact ⟨hx.2.2,hy.2.2⟩
  have he:=weak_spatialMollification_L1_error μ p px py
    (S.localizedCenteredDensity_measurable L χ hχ.continuous.measurable)
    hip' hpx.1 hpy.1 hw m
  have hx : (∫ w,|px w| ∂μ.prod volume)≤B*C+Bx*(d.T-δ):=by
    have hh:=hpx.2
    change (∫ w,|px w| ∂μ.prod volume)≤B*(∫ w,|G.price n w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))+Bx*(∫ w,|L.density w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) at hh
    rw [hm] at hh
    have hmul:=mul_le_mul_of_nonneg_left hxb hB
    change B*(∫ w,|G.price n w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))≤B*C at hmul
    linarith
  have hy : (∫ w,|py w| ∂μ.prod volume)≤B*C+By*(d.T-δ):=by
    have hh:=hpy.2
    change (∫ w,|py w| ∂μ.prod volume)≤B*(∫ w,|(F.dissipation n).Dy w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))+By*(∫ w,|L.density w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) at hh
    rw [hm] at hh
    have hmul:=mul_le_mul_of_nonneg_left hyb hB
    change B*(∫ w,|(F.dissipation n).Dy w| ∂μ.prod (rectangleMeasure g.initial.Lx g.initial.Ly))≤B*C at hmul
    linarith
  apply he.trans
  have hbxy : (∫ w,|px w| ∂μ.prod volume)+(∫ w,|py w| ∂μ.prod volume)≤
      2*B*C+(Bx+By)*(d.T-δ):=by linarith
  calc
    _ ≤ (2/((m:ℝ)+1))*(2*B*C+(Bx+By)*(d.T-δ)) :=
      mul_le_mul_of_nonneg_left hbxy (by positivity)
    _ = _ := by ring

end OriginalLSVCoefficientValues
end
end LSV
