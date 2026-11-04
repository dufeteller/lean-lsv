import LSV.Classical.CenteredDensityTimewise
import LSV.Classical.CompactLawConvolution

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ContDiff NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A bounded nonnegative Borel test transfers from the real law to the
same centred density at almost every time. -/
theorem centeredLaw_bounded_nonnegative_integral_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ×ℝ→ℝ) (hU : Measurable U)
    (hU0 : ∀ z,0≤U z) (B : ℝ) (hUB : ∀ z,U z≤B) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      (∫ z,U z ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)))=
        ∫ z,S.centeredDensity L (t,z)*U z ∂volume := by
  have hp:=S.centeredDensity_integrable_nonnegative L
  have hi:=hp.1.prod_right_ae.filter_mono (ae_mono (Measure.restrict_le_self (s:=Icc 0 g.T)))
  have hn:=(Measure.ae_ae_of_ae_prod hp.2).filter_mono
    (ae_mono (Measure.restrict_le_self (s:=Icc 0 g.T)))
  have he:=S.centeredLaw_zeroExtension_lintegral_timewise hg L
    (fun w=>ENNReal.ofReal (U w.2)) (hU.ennreal_ofReal.comp measurable_snd)
  filter_upwards [hi,hn,he] with t hit hnt het
  have hiU : Integrable U (S.centeredLaw hg L t : Measure (ℝ×ℝ)) := by
    apply (integrable_const B).mono' hU.aestronglyMeasurable
    exact ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (hU0 z)] using hUB z)
  have hiPU : Integrable (fun z=>S.centeredDensity L (t,z)*U z) volume :=
    hit.mul_bdd hU.aestronglyMeasurable (ae_of_all _ (fun z=>by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hU0 z)] using hUB z))
  have hPU0 : ∀ᵐ z ∂volume,0≤S.centeredDensity L (t,z)*U z:=
    hnt.mono (fun z hz=>mul_nonneg hz (hU0 z))
  have hleft:=ofReal_integral_eq_lintegral_ofReal hiU (ae_of_all _ hU0)
  have hright:=ofReal_integral_eq_lintegral_ofReal hiPU hPU0
  have hprod : (∫⁻ z,ENNReal.ofReal (S.centeredDensity L (t,z))*ENNReal.ofReal (U z) ∂volume)=
      ∫⁻ z,ENNReal.ofReal (S.centeredDensity L (t,z)*U z) ∂volume := by
    apply lintegral_congr_ae
    exact hnt.mono (fun z hz=>(ENNReal.ofReal_mul hz).symm)
  have hh:=hleft.trans (het.trans (hprod.trans hright.symm))
  have hhreal:=congrArg ENNReal.toReal hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hU0),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hPU0)] using hhreal

/-- Every fixed centre of the law convolution agrees with convolution of
the same occupation density, almost everywhere in time. -/
theorem centeredLaw_mollification_identity_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hχ0 : ∀ z,0≤χ z) (m : ℕ) (z : ℝ×ℝ) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t) z=
        lsvMollify m (fun y=>χ y*S.centeredDensity L (t,y)) z := by
  obtain ⟨B,hB,hb,_,_⟩:=smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  obtain ⟨C,hC,hc,_,_⟩:=smooth_compact_spatial_bounded_lipschitz (lsvKernel m)
    (lsvKernel_smooth m) (lsvKernel_compact m)
  have hU : Measurable (fun y=>χ y*lsvKernel m (z-y)):=
    hχ.continuous.measurable.mul ((lsvKernel_smooth m).continuous.measurable.comp
      (measurable_const.sub measurable_id))
  have h0 (y : ℝ×ℝ) : 0≤χ y*lsvKernel m (z-y):=mul_nonneg (hχ0 y) (lsvKernel_nonneg m _)
  have hUB (y : ℝ×ℝ) : χ y*lsvKernel m (z-y)≤B*C := by
    rw [←abs_of_nonneg (h0 y),abs_mul]
    exact mul_le_mul (hb y) (hc _) (abs_nonneg _) hB
  have he:=S.centeredLaw_bounded_nonnegative_integral_timewise hg L _ hU h0 (B*C) hUB
  filter_upwards [he] with t ht
  change (∫ y,χ y*lsvKernel m (z-y) ∂(S.centeredLaw hg L t : Measure (ℝ×ℝ)))=_
  rw [ht,lsvMollify_eq_right,convolution_def]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by change _=χ y*S.centeredDensity L (t,y)*lsvKernel m (z-y); ring)

/-- A common exceptional set works for ALL convolution centres. Equality
on a countable dense set is extended using the proved spatial continuity. -/
theorem centeredLaw_mollification_identity_all_centres (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hχ0 : ∀ z,0≤χ z) (m : ℕ) :
    ∀ᵐ t ∂compactTimeMeasure g.T,∀ z : ℝ×ℝ,
      localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t) z=
        lsvMollify m (fun y=>χ y*S.centeredDensity L (t,y)) z := by
  obtain ⟨B,hB,hb,_,_⟩:=smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  obtain ⟨C,hC,hc,A,hA⟩:=smooth_compact_spatial_bounded_lipschitz (lsvKernel m)
    (lsvKernel_smooth m) (lsvKernel_compact m)
  have hi:=(S.centeredDensity_integrable_nonnegative L).1.prod_right_ae.filter_mono
    (ae_mono (Measure.restrict_le_self (s:=Icc 0 g.T)))
  have he : ∀ᵐ t ∂compactTimeMeasure g.T,∀ k : ℕ,
      localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t) (TopologicalSpace.denseSeq (ℝ×ℝ) k)=
        lsvMollify m (fun y=>χ y*S.centeredDensity L (t,y)) (TopologicalSpace.denseSeq (ℝ×ℝ) k) :=
    ae_all_iff.mpr (fun k=>S.centeredLaw_mollification_identity_timewise hg L χ hχ hcχ hχ0 m _)
  filter_upwards [hi,he] with t hit het
  have hiχ : Integrable (fun y=>χ y*S.centeredDensity L (t,y)) volume := by
    exact (hit.mul_bdd hχ.continuous.aestronglyMeasurable
      (ae_of_all _ (fun y=>by simpa only [Real.norm_eq_abs] using hb y))).congr
        (ae_of_all _ (fun y=>mul_comm _ _))
  have hcLaw : Continuous (localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t)) := by
    have hl : LipschitzWith ⟨B*A,by positivity⟩
        (localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t)) :=
      LipschitzWith.of_dist_le_mul (fun z w=>by
        change |localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t) z-
          localizedLawConvolution χ (lsvKernel m) (S.centeredLaw hg L t) w|≤B*(A:ℝ)*dist z w
        exact localizedLawConvolution_spatial_bound χ (lsvKernel m)
          hχ.continuous.measurable (lsvKernel_smooth m).continuous.measurable
          B C hB hb hc A hA _ z w)
    exact hl.continuous
  have heq:=(TopologicalSpace.denseRange_denseSeq (ℝ×ℝ)).equalizer hcLaw
    (lsvMollify_smooth m _ hiχ).continuous (funext het)
  exact fun z=>congrFun heq z

end ClassicalSelectedFiniteDensitySequence
end
end LSV
