import LSV.Classical.OriginalWholeSpaceFactorDerivative
import LSV.SpaceTimeWeightedRootChain
import LSV.RealWeightMomentInterpolation

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- All nonendpoint factor root derivatives of the same whole-space
limit, with one raw derivative chosen before the exponent. The original
G0 moment assumptions supply each exact inverse-weight moment. There is
no price-gradient conclusion in this theorem. -/
theorem periodicEntropyFamily_limit_factor_roots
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
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hp : Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))))
    (hp0 : ∀ᵐ w ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))),0≤p w)
    (hpt : Tendsto (fun n=>∫ w,
      |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
      ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
    ∃ Dy : ℝ×(ℝ×ℝ)→ℝ,Integrable Dy μ ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dy w*φ w ∂μ)=
        -(∫ w,p w*spaceTimeTestSpatialDerivative (0,1) φ w ∂μ)) ∧
      ∀ r : ℝ, 1 < r → r < 2 →
        MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) μ ∧
        MemLp (fun w=>rootGradient (1/r) (p w) (Dy w)) (ENNReal.ofReal r) μ ∧
        (∀ᵐ t ∂volume.restrict (Icc δ d.T),HasWeakDirectionalDerivative
          (fun z=>(p (t,z))^(1/r))
          (fun z=>rootGradient (1/r) (p (t,z)) (Dy (t,z))) (0,1)) := by
  intro μ
  let ν:=(compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))
  have hsub : Icc δ d.T⊆Icc 0 d.T:=fun t ht=>⟨hδ.le.trans ht.1,ht.2⟩
  have hμ : μ≤ν:=Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hpμ:=hp.mono_measure hμ
  have hp0μ:=hp0.filter_mono (ae_mono hμ)
  have ht : ∀ᵐ w ∂μ,w.1∈Icc 0 d.T := by
    have hh : ∀ᵐ w ∂ν,w.1∈Icc 0 d.T:=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    exact hh.filter_mono (ae_mono hμ)
  have hη : ∀ᵐ w ∂μ,0<d.eta (w.1,w.2.2):=ht.mono (fun w hw=>(d.eta_bounds w.1 hw w.2.2).1)
  obtain ⟨B,hB,Dy,hDy,hEi,hweak,hzero,hbudget⟩:=d.periodicEntropyFamily_limit_factor_derivative
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec σ hσ p hp hp0 hpt δ hδ hδT
  refine ⟨Dy,hDy,hweak,?_⟩
  intro r hr hr2
  let β:=r/(2-r)
  have hβ : 0≤β:=by dsimp [β];positivity
  have hm : ∀ k : ℕ,Integrable (fun w=>(d.primitiveWeight 2 w)^k*p w) μ:=fun k=>
    (d.periodicEntropyFamily_weighted_products_tendsto hT lam hlam μ₀ hi₀ σ hσ p hp hpt 2 k).1.mono_measure hμ
  have hwp : ∀ᵐ w ∂μ,0≤d.primitiveWeight 2 w:=hη.mono (fun w hw=>inv_nonneg.mpr hw.le)
  have hmom:=integrable_real_weight_of_nat_moments p (d.primitiveWeight 2) hpμ hp0μ hwp
    (d.primitiveWeight_measurable 2).aestronglyMeasurable hm (2*β) (by positivity)
  have hmom' : Integrable (fun w=>p w*((d.eta (w.1,w.2.2))^2)^(-β)) μ:=by
    apply hmom.congr
    filter_upwards [hη] with w hw
    congr 1
    change ((d.eta (w.1,w.2.2))⁻¹)^(2*β)=((d.eta (w.1,w.2.2))^2)^(-β)
    rw [factor_square_inverse_power _ β hw.le,
      show -2*β=-(2*β) by ring,Real.rpow_neg_eq_inv_rpow]
  have hres:=spaceTime_weighted_root_chain (volume.restrict (Icc δ d.T)) p Dy
    (fun w=>(d.eta (w.1,w.2.2))^2) hpμ hDy hp0μ
    (hη.mono (fun w hw=>sq_pos_of_pos hw)) (ae_of_all _ hzero)
    (0,1) hweak r hr hr2 hEi hmom'
  exact ⟨hres.1,hres.2.1,hres.2.2.1⟩

/-- Construction from the original real-factor assumptions of one density
with all strong root convergences and genuine factor Sobolev derivatives.
The same subsequence and density work for every delta and exponent. The
price derivative and stochastic reconstruction are separate obligations. -/
theorem original_whole_space_factor_regular_density
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ×ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ×ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    ∃ σ : ℕ→ℕ,StrictMono σ ∧ ∃ p : ℝ×(ℝ×ℝ)→ℝ,
      Measurable p ∧ (∀ w,0≤p w) ∧
      Integrable p ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
      (∀ᵐ t ∂compactTimeMeasure d.T,(∫ z,p (t,z) ∂volume)=1) ∧
      Tendsto (fun n=>∫ w,
        |d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w-p w|
        ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0) ∧
      (∀ r : ℝ, 1 ≤ r →
        MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r)
          ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ))) ∧
        Tendsto (fun n=>∫ w,
          |(d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n) w)^(1/r)-(p w)^(1/r)|^r
          ∂((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))) atTop (𝓝 0)) ∧
      ∀ δ : ℝ, 0 < δ → δ < d.T →
        let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
        ∃ Dy : ℝ×(ℝ×ℝ)→ℝ,Integrable Dy μ ∧
          (∀ φ : smoothCompactSpaceTimeTests,(∫ w,Dy w*φ w ∂μ)=
            -(∫ w,p w*spaceTimeTestSpatialDerivative (0,1) φ w ∂μ)) ∧
          ∀ r : ℝ, 1 < r → r < 2 →
            MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) μ ∧
            MemLp (fun w=>rootGradient (1/r) (p w) (Dy w)) (ENNReal.ofReal r) μ ∧
            (∀ᵐ t ∂volume.restrict (Icc δ d.T),HasWeakDirectionalDerivative
              (fun z=>(p (t,z))^(1/r))
              (fun z=>rootGradient (1/r) (p (t,z)) (Dy (t,z))) (0,1)) := by
  obtain ⟨σ,hσ,p,hpm,hp0,hpi,hp1,hpt,hpa⟩:=
    d.original_whole_space_density_subsequence hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec
  refine ⟨σ,hσ,p,hpm,hp0,hpi,hp1,hpt,?_,?_⟩
  · intro r hr
    have hh:=same_density_all_root_limits ((compactTimeMeasure d.T).prod (volume : Measure (ℝ×ℝ)))
      (fun n=>d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ (σ n)) p
      (fun n=>d.periodicEntropyFamilyDensity_integrable hT lam hlam.le μ₀ (σ n)) hpi
      (fun n=>d.periodicEntropyFamilyDensity_nonnegative hT lam hlam.le μ₀ (σ n))
      (ae_of_all _ hp0) hpt r hr
    exact ⟨hh.1,hh.2.2⟩
  · intro δ hδ hδT
    exact d.periodicEntropyFamily_limit_factor_roots hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm
      hb hsec σ hσ p hpi (ae_of_all _ hp0) hpt δ hδ hδT

end OriginalLSVCoefficientValues
end
end LSV
