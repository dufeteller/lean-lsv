import LSV.LocalizedItoCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Polarization of the proved quadratic identities produces a bilinear
compensated martingale. Its compensator is a version of the integral of F*G.
Both integrals are against the same Brownian driver. This does not yet assert
a mixed-bracket formula for two distinct correlated Brownian drivers. -/
theorem IsFiniteEnergyItoIntegral.exists_cross_compensator
    {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) d.T → Ω → ℝ} {F G : ℝ → Ω → ℝ}
    {J K : Icc (0:ℝ) d.T → Ω → ℝ}
    (hJ : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W F J)
    (hK : d.IsFiniteEnergyItoIntegral hT.le μ ℱ W G K)
    (hJa : StronglyAdapted ℱ J) (hKa : StronglyAdapted ℱ K)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω=>(W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀t,MemLp (W t) 2 μ) :
    ∃A : Icc (0:ℝ) d.T → Ω → ℝ,StronglyAdapted ℱ A ∧ (∀t,Integrable (A t) μ) ∧
      (∀t,A t=ᵐ[μ] (fun ω=>∫s in Ioc 0 t.1,F s ω*G s ω)) ∧
      Martingale (fun t ω=>J t ω*K t ω-A t ω) ℱ μ := by
  obtain ⟨AJ,hAJa,hAJi,hAJe,hAJM⟩:=hJ.exists_square_compensator (hT:=hT) hJa hW hQ hW2
  obtain ⟨AK,hAKa,hAKi,hAKe,hAKM⟩:=hK.exists_square_compensator (hT:=hT) hKa hW hQ hW2
  obtain ⟨AD,hADa,hADi,hADe,hADM⟩:=(hJ.sub hK hW2).exists_square_compensator
    (hT:=hT) (hJa.sub hKa) hW hQ hW2
  refine ⟨(fun t ω=>(AJ t ω+AK t ω-AD t ω)/2),
    (fun t=>by
      simpa only [div_eq_mul_inv,Pi.add_apply,Pi.sub_apply] using
        ((hAJa t).add (hAKa t) |>.sub (hADa t)).mul_const ((2:ℝ)⁻¹)),
    (fun t=>((hAJi t).add (hAKi t) |>.sub (hADi t)).div_const 2),?_,?_⟩
  · intro t
    have hF:=(timeLaw_memLp_prefix μ d.T t.1 t.2.2 F hJ.integrand_memLp).integrable_sq.prod_right_ae
    have hG:=(timeLaw_memLp_prefix μ d.T t.1 t.2.2 G hK.integrand_memLp).integrable_sq.prod_right_ae
    filter_upwards [hAJe t,hAKe t,hADe t,hF,hG] with ω hAj hAk hAd hf hg
    have hf2 : MemLp (fun s=>F s ω) 2 (volume.restrict (Ioc 0 t.1)):=
      (memLp_two_iff_integrable_sq ((hJ.integrand_measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hf
    have hg2 : MemLp (fun s=>G s ω) 2 (volume.restrict (Ioc 0 t.1)):=
      (memLp_two_iff_integrable_sq ((hK.integrand_measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hg
    have hp:=integral_square_sub_polarization (volume.restrict (Ioc 0 t.1))
      (fun s=>F s ω) (fun s=>G s ω) hf2 hg2
    change (AJ t ω+AK t ω-AD t ω)/2=∫s in Ioc 0 t.1,F s ω*G s ω
    rw [hAj,hAk,hAd]
    linarith
  · have hm:=((hAJM.add hAKM).sub hADM).smul (1/2:ℝ)
    convert hm using 1
    funext t ω
    simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
    ring

end OriginalLSVCoefficientValues
end
end LSV
