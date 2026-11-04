import LSV.Classical.OriginalUniformMollificationError
import LSV.Classical.OriginalLawConvolutionCompactness
import LSV.Classical.CenteredLawConvolutionIdentity
import LSV.Classical.OriginalGlobalDensityExtraction
import LSV.MeasurableEmbeddingBCFL1
import LSV.WeakLocalization

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Local strong L1 compactness of the actually constructed expanding-torus
family. Compact approximants are the actual law convolutions; their error
comes from the genuine localized weak derivatives of the SAME densities. -/
theorem periodicEntropyFamily_local_density_totallyBounded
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
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) (R : ℝ) (hR : 0<R) :
    TotallyBounded (range (fun n=>
      ((d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ n).restrict
        (s:=Icc δ d.T ×ˢ Metric.closedBall (0:ℝ×ℝ) R)).toL1
          (d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n))) := by
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  let A:=Icc δ d.T ×ˢ Metric.closedBall (0:ℝ×ℝ) R
  let ν:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  let μ:=ν.restrict A
  let μδ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
  let Z:=(Icc (0:ℝ) d.T)×Metric.closedBall (0:ℝ×ℝ) R
  let e : Z→ℝ×(ℝ×ℝ):=fun w=>(w.1,w.2)
  have he : MeasurableEmbedding e:=
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).prodMap
      (MeasurableEmbedding.subtype_coe Metric.isClosed_closedBall.measurableSet)
  have hA : MeasurableSet A:=measurableSet_Icc.prod Metric.isClosed_closedBall.measurableSet
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμeq : μ=(volume.restrict (Icc δ d.T)).prod
      ((volume : Measure (ℝ×ℝ)).restrict (Metric.closedBall 0 R)) := by
    dsimp only [μ,ν,A,compactTimeMeasure]
    rw [←Measure.prod_restrict,Measure.restrict_restrict measurableSet_Icc,
      inter_eq_left.mpr hsub]
  have hμle : μ≤μδ:=by
    rw [hμeq]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  letI : IsFiniteMeasure ((volume : Measure (ℝ×ℝ)).restrict (Metric.closedBall 0 R)):=
    isFiniteMeasure_restrict.mpr (isCompact_closedBall (0:ℝ×ℝ) R).measure_lt_top.ne
  letI : IsFiniteMeasure μ:=by rw [hμeq];infer_instance
  let f:=d.periodicEntropyFamilyDensity hT lam hlam.le μ₀
  let hf : ∀ n,Integrable (f n) μ:=fun n=>
    (d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ n).restrict
  let u : ℕ→Lp ℝ 1 μ:=fun n=>(hf n).toL1 (f n)
  change TotallyBounded (range u)
  obtain ⟨χ,hχb,hχone⟩:=exists_smooth_cutoff_for_compact
    (Metric.closedBall (0:ℝ×ℝ) R) (isCompact_closedBall (0:ℝ×ℝ) R)
  have hχ0 : ∀ z,0≤χ z:=fun z=>(hχb z).1
  obtain ⟨N0,C,hC,herror⟩:=d.periodicEntropyFamily_uniform_mollification_error
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
    χ χ.property.1 χ.property.2
  apply totallyBounded_of_eventual_compact_approximations u
  intro ε hε
  obtain ⟨m,hm⟩:=exists_nat_gt (C/ε)
  have hmε : C/((m:ℝ)+1)≤ε:=by
    apply (div_le_iff₀ (show 0<(m:ℝ)+1 by positivity)).mpr
    have hh:=(div_lt_iff₀ hε).mp hm
    nlinarith
  obtain ⟨N1,G,hG,hcompact⟩:=d.periodicEntropyFamily_lawConvolution_compact
    hT lam hlam μ₀ hi₀ χ χ.property.1 χ.property.2 m R
  refine ⟨embeddedBCFtoL1 μ he '' closure (range G),
    embeddedBCFtoL1_compact_image μ he _ hcompact,max N0 N1,?_⟩
  intro n hn
  have hn0 : N0≤n:=(le_max_left _ _).trans hn
  have hn1 : N1≤n:=(le_max_right _ _).trans hn
  let j : {n : ℕ // N1≤n}:=⟨n,hn1⟩
  refine ⟨embeddedBCFtoL1 μ he (G j),⟨G j,subset_closure (mem_range_self j),rfl⟩,?_⟩
  let S:=F.systems n
  let L:=F.limit n
  let p:=S.localizedCenteredDensity L χ
  let v:=spatialMollification m p
  obtain ⟨hip,herr⟩:=herror n hn0
  have hip' : Integrable p μδ:=hip
  have hiv : Integrable v μδ:=spatialMollification_integrable (volume.restrict (Icc δ d.T)) m p
    (S.localizedCenteredDensity_measurable L χ χ.property.1.continuous.measurable) hip'
  have haeA : ∀ᵐ w ∂μ,w∈A:=ae_restrict_mem hA
  have hfp : f n=ᵐ[μ]p := by
    filter_upwards [haeA] with w hw
    have hc : χ w.2=1:=(hχone w.2 hw.2).eq_of_nhds
    change S.centeredDensity L w=χ w.2*S.centeredDensity L w
    rw [hc,one_mul]
  have htime:=(S.centeredLaw_mollification_identity_all_centres
    (d.classicalScalarCurve_profile hT n lam hlam.le μ₀) L χ χ.property.1 χ.property.2 hχ0 m)
  have htimeν : ∀ᵐ w ∂ν,∀ z : ℝ×ℝ,
      localizedLawConvolution χ (lsvKernel m)
        (S.centeredLaw (d.classicalScalarCurve_profile hT n lam hlam.le μ₀) L w.1) z=
      lsvMollify m (fun y=>χ y*S.centeredDensity L (w.1,y)) z:=
    Measure.quasiMeasurePreserving_fst.ae htime
  have hge : embeddedBCF e (G j)=ᵐ[μ]v := by
    filter_upwards [haeA,htimeν.filter_mono (ae_mono Measure.restrict_le_self)] with w hw ht
    let z : Z:=(⟨w.1,hsub hw.1⟩,⟨w.2,hw.2⟩)
    have hez : e z=w:=rfl
    rw [←hez,embeddedBCF_at he (G j) z,hG j z]
    exact ht w.2
  change dist ((hf n).toL1 (f n))
    ((embeddedBCF_integrable μ he (G j)).toL1 (embeddedBCF e (G j)))≤ε
  rw [actual_toL1_distance]
  have heint : (∫ w,|f n w-embeddedBCF e (G j) w| ∂μ)=∫ w,|v w-p w| ∂μ:=by
    apply integral_congr_ae
    filter_upwards [hfp,hge] with w hpw hgw
    rw [hpw,hgw,abs_sub_comm]
  rw [heint]
  have hmon:=integral_mono_measure hμle (ae_of_all _ (fun w=>abs_nonneg (v w-p w)))
    (hiv.sub hip').abs
  exact hmon.trans ((herr m).trans hmε)

end OriginalLSVCoefficientValues
end
end LSV
