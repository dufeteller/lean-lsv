import LSV.Classical.OriginalUniformRawGradients

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

private theorem integral_le_mass_add_power {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f : Ω→ℝ) (r : ℝ) (hr : 1≤r)
    (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ,0≤f x)
    (hfr : Integrable (fun x=>(f x)^r) μ) :
    (∫ x,f x ∂μ)≤μ.real univ+(∫ x,(f x)^r ∂μ) := by
  have hb : ∀ᵐ x ∂μ,f x≤1+(f x)^r := by
    filter_upwards [hf0] with x hx
    by_cases hx1 : f x≤1
    · exact hx1.trans (by linarith [Real.rpow_nonneg hx r])
    · exact (Real.self_le_rpow_of_one_le (le_of_not_ge hx1) hr).trans (by linarith)
  have hh:=integral_mono_ae hf ((integrable_const (1:ℝ)).add hfr) hb
  simp only [Pi.add_apply] at hh
  simpa only [integral_add (integrable_const (1:ℝ)) hfr,integral_const,smul_eq_mul,mul_one] using hh

namespace OriginalLSVCoefficientValues
/-- Uniform space-time L1 budgets of the same genuine weak raw derivatives,
ready for an interior cutoff. No derivative of the zero extension is claimed. -/
theorem periodicEntropyFamily_uniform_raw_L1
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (h : d.ClassicalSourceDerivatives)
    (K : ℝ) (hK : 0≤K) (D DD : ℝ × ℝ→ℝ)
    (hDm : Measurable D) (hDDm : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
    let G:=F.weakGradientFamily
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,
      let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
      let μ:=(volume.restrict (Icc δ d.T)).prod (rectangleMeasure g.initial.Lx g.initial.Ly)
      Integrable (G.price n) μ ∧ Integrable (F.dissipation n).Dy μ ∧
      (∫ w,|G.price n w| ∂μ)≤C ∧ (∫ w,|(F.dissipation n).Dy w| ∂μ)≤C := by
  intro F G
  obtain ⟨C,hC,hraw⟩ := d.periodicEntropyFamily_uniform_raw_gradients
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec (3/2) (by norm_num) (by norm_num) δ hδ hδT
  refine ⟨d.T-δ+C,by linarith,?_⟩
  intro n
  dsimp only
  let g:=d.classicalScalarCurve hT n lam hlam.le μ₀
  let ν:=rectangleMeasure g.initial.Lx g.initial.Ly
  have hsub : Icc δ d.T⊆Ioc 0 d.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hle : (volume.restrict (Icc δ d.T)).prod ν≤activeRectMeasure d.T g.initial.Lx g.initial.Ly:=
    Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
  have hx:=(G.weak_price n).2.1.mono_measure hle
  have hy:=(F.dissipation n).wy.2.1.mono_measure hle
  obtain ⟨_,_,_,hix,hiy,hbx,hby⟩:=hraw n
  have he : volume.restrict (Icc δ d.T)=volume.restrict (Ioc δ d.T):=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ))).symm
  have hiX : Integrable (fun t=>(∫ z,|G.price n (t,z)| ∂ν)^(3/2:ℝ)) (volume.restrict (Icc δ d.T)):=by
    rw [he];exact hix
  have hiY : Integrable (fun t=>(∫ z,|(F.dissipation n).Dy (t,z)| ∂ν)^(3/2:ℝ)) (volume.restrict (Icc δ d.T)):=by
    rw [he];exact hiy
  have hbound (A : ℝ × (ℝ × ℝ)→ℝ) (hi : Integrable A ((volume.restrict (Icc δ d.T)).prod ν))
      (hip : Integrable (fun t=>(∫ z,|A (t,z)| ∂ν)^(3/2:ℝ)) (volume.restrict (Icc δ d.T)))
      (hb : (∫ t in δ..d.T,(∫ z,|A (t,z)| ∂ν)^(3/2:ℝ))≤C) :
      (∫ w,|A w| ∂(volume.restrict (Icc δ d.T)).prod ν)≤d.T-δ+C := by
    rw [integral_prod _ hi.abs]
    have hh:=integral_le_mass_add_power (volume.restrict (Icc δ d.T))
      (fun t=>∫ z,|A (t,z)| ∂ν) (3/2) (by norm_num) hi.abs.integral_prod_left
      (ae_of_all _ (fun _=>integral_nonneg (fun _=>abs_nonneg _))) hip
    have hm : (volume.restrict (Icc δ d.T)).real univ=d.T-δ:=by
      simp [Measure.real,Real.volume_Icc,hδT.le]
    rw [hm] at hh
    have hbb : (∫ t in Icc δ d.T,(∫ z,|A (t,z)| ∂ν)^(3/2:ℝ))≤C:=by
      rw [he];simpa only [intervalIntegral.integral_of_le hδT.le] using hb
    exact hh.trans (by linarith)
  exact ⟨hx,hy,hbound _ hx hiX hbx,hbound _ hy hiY hby⟩

end OriginalLSVCoefficientValues
end
end LSV
