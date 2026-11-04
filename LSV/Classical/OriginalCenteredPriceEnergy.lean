import LSV.Classical.ActualRawPriceEnergyTime
import LSV.Classical.OriginalPriceWeightMoment
import LSV.Classical.OriginalCenteredFactorEnergy
import LSV.Classical.CenteredFluxAlgebra

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- The null-weight implication also transfers through the actual
centering map. No derivative across a zero-extension boundary is asserted. -/
theorem centeredSpaceTimeField_zero_imp_ae (κ : Measure ℝ) [SFinite κ] (Lx Ly : ℝ)
    (D c : ℝ×(ℝ×ℝ)→ℝ)
    (hz : ∀ᵐ w ∂κ.prod (rectangleMeasure Lx Ly),c w=0→D w=0) :
    ∀ᵐ w ∂κ.prod (volume : Measure (ℝ×ℝ)),
      centeredSpaceTimeField Lx Ly c w=0→centeredSpaceTimeField Lx Ly D w=0 := by
  let Z:=fun w=>if c w=0 then D w else 0
  have hZ : Z=ᵐ[κ.prod (rectangleMeasure Lx Ly)](fun _=>0):=by
    filter_upwards [hz] with w hw
    dsimp only [Z]
    split_ifs with hc
    · exact hw hc
    · rfl
  have hh:=centeredSpaceTimeField_congr_ae κ Lx Ly Z (fun _=>0) hZ
  filter_upwards [hh] with w hw
  dsimp only [centeredSpaceTimeField] at hw ⊢
  by_cases hc : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hc] at hw ⊢
    intro hz
    simpa only [Z,if_pos hz] using hw
  · simp only [indicator_of_notMem hc,implies_true]

namespace OriginalLSVCoefficientValues

/-- The already constructed raw price derivative in physical coordinates. -/
def periodicEntropyFamilyPriceDerivative (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) : ℝ×(ℝ×ℝ)→ℝ :=
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  centeredSpaceTimeField g.initial.Lx g.initial.Ly (F.weakGradientFamily.price n)

/-- Perspective density p(1+K)/w in the same physical coordinates. -/
def periodicEntropyFamilyPriceInverseDensity (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  d.periodicEntropyFamilyPriceMultiplier hT lam hlam μ₀ n w*
    d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w

theorem periodicEntropyFamily_price_inverseDensity_centered (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) :
    let F:=d.periodicEntropyFamily hT lam hlam μ₀
    let g:=d.classicalScalarCurve hT n lam hlam μ₀
    d.periodicEntropyFamilyPriceInverseDensity hT lam hlam μ₀ n w=
      centeredSpaceTimeField g.initial.Lx g.initial.Ly
        ((F.systems n).rawPricePerspectiveWeight (F.limit n)) w := by
  intro F g
  have hc : (g.initial.Lx/2,g.initial.Ly/2)=(driftTorusRadius n,driftTorusRadius n):=by
    change ((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)=_
    congr 1 <;> ring
  have he : (F.systems n).rawPricePerspectiveWeight (F.limit n)=
      (fun u=>(F.systems n).rawPricePerspectiveMultiplier (F.limit n) u*(F.limit n).density u):=by
    ext u
    dsimp [ClassicalSelectedFiniteDensitySequence.rawPricePerspectiveWeight,
      ClassicalSelectedFiniteDensitySequence.rawPricePerspectiveMultiplier]
    ring
  rw [he,centeredSpaceTimeField_mul,hc]
  rfl

theorem periodicEntropyFamily_price_test_eventually
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (δ : ℝ) (hδ : 0<δ) (φ : smoothCompactSpaceTimeTests) :
    ∀ᶠ n in atTop,
      (∫ w,d.periodicEntropyFamilyPriceDerivative hT lam hlam μ₀ n w*φ w
        ∂(volume.restrict (Icc δ d.T)).prod volume)=
      -(∫ w,d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w*
        spaceTimeTestSpatialDerivative (1,0) φ w ∂(volume.restrict (Icc δ d.T)).prod volume) := by
  filter_upwards [compact_spaceTime_test_eventually_interior φ] with n hn
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  have hsub : Icc δ d.T⊆Ioc 0 d.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hκ : volume.restrict (Icc δ d.T)≤activeTimeMeasure d.T:=Measure.restrict_mono hsub le_rfl
  apply (F.systems n).centered_price_spaceTime_test (F.limit n) (F.weakGradientFamily.price n)
    (F.weakGradientFamily.weak_price n) (volume.restrict (Icc δ d.T)) hκ φ
  intro w hw
  change w.2+((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)∈
    Ioo 0 (2*driftTorusRadius n) ×ˢ Ioo 0 (2*driftTorusRadius n)
  simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using hn w hw

/-- Uniform raw-price perspective energies, derived from the same original
entropy family and scalar score bound. This auxiliary route uses the G0
moment budget and is not asserted for finite-moment/Heston classes. -/
theorem periodicEntropyFamily_uniform_centered_price_energy
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (Da DDa : ℝ×ℝ→ℝ)
    (hDm : Measurable Da) (hDDm : Measurable DDa)
    (hb : ∀ᵐ z ∂volume.restrict {z:ℝ×ℝ | z.1∈Icc 0 d.T},|Da z|+|DDa z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>Da (t,x)) ∧
      HasWeakScalarDerivative (fun x=>Da (t,x)) (fun x=>DDa (t,x)))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
    ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,
      let Dn:=d.periodicEntropyFamilyPriceDerivative hT lam hlam.le μ₀ n
      let cn:=d.periodicEntropyFamilyPriceInverseDensity hT lam hlam.le μ₀ n
      Integrable Dn μ ∧ Integrable cn μ ∧ (∀ᵐ w ∂μ,0≤cn w) ∧
      (∀ᵐ w ∂μ,cn w=0→Dn w=0) ∧
      Integrable (fun w=>(Dn w)^2/cn w) μ ∧ (∫ w,(Dn w)^2/cn w ∂μ)≤B := by
  intro μ
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  obtain ⟨C,U,B,hC,hU,hB,he⟩:=d.periodicEntropyFamily_uniform_entropy
    hT lam hlam μ₀ hi₀ h K hK Da DDa hDm hDDm hb hsec δ hδ hδT
  obtain ⟨J,hJ,hscore⟩:=d.classical_actual_uniform_root_score hT K 2 hK (by norm_num)
    Da DDa hDm hDDm hb hsec δ hδ
  obtain ⟨CQ,hCQ,hQ⟩:=d.classical_actual_uniform_price_weight_square hT lam hlam μ₀ hi₀
  obtain ⟨_,_,hval,_,_⟩:=originalLocalVarianceApproximation_properties
    d.T d.amin d.amax K d.amin_pos d.amin_le_amax hK d.a Da DDa
    d.a_measurable hDm hDDm d.a_bounds hb hsec
  have hamin : 0<d.amin:=d.amin_pos
  refine ⟨2/d.amin*B+2*J*(d.T-δ),by positivity,?_⟩
  intro n Dn cn
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let S:=F.systems n
  let L:=F.limit n
  let r:=F.dissipation n
  let D:=F.weakGradientFamily.price n
  let κ:=volume.restrict (Icc δ d.T)
  let ν:=rectangleMeasure g.initial.Lx g.initial.Ly
  have hw:=F.weakGradientFamily.weak_price n
  have hz:=F.weakGradientFamily.zero_price n
  have hsub : Icc δ d.T⊆Ioc 0 d.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hκ : κ≤activeTimeMeasure d.T:=Measure.restrict_mono hsub le_rfl
  have hle : κ.prod ν≤activeRectMeasure d.T g.initial.Lx g.initial.Ly:=Measure.prod_mono hκ le_rfl
  have hsub' : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hle' : κ.prod ν≤S.occupationBase:=Measure.prod_mono
    (Measure.restrict_mono hsub' le_rfl) le_rfl
  have hg:=d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hpos : ∀ᵐ w ∂κ.prod ν,0≤S.rawPricePerspectiveWeight L w ∧
      (S.rawPricePerspectiveWeight L w=0→D w=0):=
    (S.rawPricePerspectiveWeight_nonnegative_zero hg L D hz).filter_mono (ae_mono hle)
  have hci : Integrable (S.rawPricePerspectiveWeight L) (κ.prod ν):=by
    have hp:=hw.1.mono_measure hle
    have hsq:=(hQ n S L).1.mono_measure hle'
    apply (hp.add hsq).mono' (S.rawPricePerspectiveWeight_measurable hg L).aestronglyMeasurable
    filter_upwards [(S.actual_density_active_rect_L1 L).2.1.filter_mono (ae_mono hle)] with w hp
    have he : S.rawPricePerspectiveWeight L w=S.rawPricePerspectiveMultiplier L w*L.density w:=by
      dsimp [ClassicalSelectedFiniteDensitySequence.rawPricePerspectiveWeight,
        ClassicalSelectedFiniteDensitySequence.rawPricePerspectiveMultiplier];ring
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    have hsq : |S.rawPricePerspectiveMultiplier L w|≤1+|S.rawPricePerspectiveMultiplier L w|^(2:ℝ):=by
      rw [Real.rpow_two];nlinarith [sq_nonneg (|S.rawPricePerspectiveMultiplier L w|-1)]
    have hh:=mul_le_mul_of_nonneg_right hsq hp
    simpa only [Pi.add_apply,add_mul,one_mul] using hh
  have hha : ∀ t∈Icc 0 g.T,∀ x,d.amin≤g.a (t,x):=by
    intro t ht x
    exact (hval n (t,x-driftTorusRadius n)).1
  obtain ⟨hei,heb⟩:=r.actual_raw_price_energy_time hg D hw hz d.amin d.amin_pos hha
    δ J hδ hδT (hscore n lam hlam.le μ₀ S)
  have hc (w:ℝ×(ℝ×ℝ)) : cn w=centeredSpaceTimeField g.initial.Lx g.initial.Ly
      (S.rawPricePerspectiveWeight L) w:=d.periodicEntropyFamily_price_inverseDensity_centered hT lam hlam.le μ₀ n w
  have hcfun : cn=centeredSpaceTimeField g.initial.Lx g.initial.Ly (S.rawPricePerspectiveWeight L):=funext hc
  have hDn : Dn=centeredSpaceTimeField g.initial.Lx g.initial.Ly D:=rfl
  have henergy (w:ℝ×(ℝ×ℝ)) : (Dn w)^2/cn w=
      centeredSpaceTimeField g.initial.Lx g.initial.Ly (fun u=>(D u)^2/S.rawPricePerspectiveWeight L u) w:=by
    rw [hDn,hc,centeredSpaceTimeField_perspective]
  obtain ⟨heI,heEq⟩:=centeredSpaceTimeField_integrable_and_integral κ g.initial.Lx g.initial.Ly _ hei
  refine ⟨(centeredSpaceTimeField_integrable_and_integral κ _ _ _ (hw.2.1.mono_measure hle)).1,
    ?_,?_,?_,?_,?_⟩
  · rw [hcfun];exact (centeredSpaceTimeField_integrable_and_integral κ _ _ _ hci).1
  · rw [hcfun];exact centeredSpaceTimeField_nonnegative κ _ _ _ (hpos.mono (fun _ h=>h.1))
  · rw [hcfun,hDn];exact centeredSpaceTimeField_zero_imp_ae κ _ _ _ _ (hpos.mono (fun _ h=>h.2))
  · simpa only [henergy] using heI
  · simp_rw [henergy]
    rw [heEq]
    obtain ⟨H,ht,_,_,_,_,_,_,_,hEn⟩:=he n
    exact heb.trans (add_le_add (mul_le_mul_of_nonneg_left hEn (by positivity : 0≤2/d.amin)) le_rfl)

end OriginalLSVCoefficientValues
end
end LSV
