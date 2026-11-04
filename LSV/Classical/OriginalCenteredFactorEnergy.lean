import LSV.Classical.CenteredFactorEnergy
import LSV.Classical.OriginalWholeSpaceWeightedProducts

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The already constructed factor derivative, in physical coordinates. -/
def periodicEntropyFamilyFactorDerivative (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) : ℝ×(ℝ×ℝ)→ℝ :=
  (d.periodicEntropyFamily hT lam hlam μ₀).dissipation n |>.centeredDy

/-- Identification of the actual perspective weight with the physical
inverse-diffusion product for which strong convergence has been proved. -/
theorem periodicEntropyFamily_factor_weight (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (n : ℕ) (w : ℝ×(ℝ×ℝ)) :
    ((d.periodicEntropyFamily hT lam hlam μ₀).dissipation n).centeredFactorInverseDensity w=
      (d.centeredPrimitiveWeight 2 n w)^2*d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w := by
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  let c : ℝ×ℝ:=(g.initial.Lx/2,g.initial.Ly/2)
  have hc : c=(driftTorusRadius n,driftTorusRadius n) := by
    change ((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)=_
    congr 1 <;> ring
  have hw : d.centeredPrimitiveWeight 2 n w=(g.timeEta (w.1,(w.2+c).2))⁻¹ := by
    change d.classicalInverseDiffusionField n (w.1,w.2+(driftTorusRadius n,driftTorusRadius n))=_
    rw [←hc]
    rfl
  rw [hw]
  change (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
    (fun z=>(F.limit n).density (w.1,z)/(g.timeEta (w.1,z.2))^2) (w.2+c)=
    (g.timeEta (w.1,(w.2+c).2))⁻¹^2*
      (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly).indicator
        (fun z=>(F.limit n).density (w.1,z)) (w.2+c)
  by_cases hz : w.2+c∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  · simp only [indicator_of_mem hz,div_eq_mul_inv,inv_pow,mul_comm]
  · simp only [indicator_of_notMem hz,mul_zero]

/-- Every compact space-time test eventually lies inside the centred cells. -/
theorem compact_spaceTime_test_eventually_interior (φ : smoothCompactSpaceTimeTests) :
    ∀ᶠ n : ℕ in atTop,∀ w∈tsupport (φ : ℝ×(ℝ×ℝ)→ℝ),
      w.2+(driftTorusRadius n,driftTorusRadius n)∈
        Ioo 0 (2*driftTorusRadius n) ×ˢ Ioo 0 (2*driftTorusRadius n) := by
  obtain ⟨R,hR,hr⟩:=φ.property.2.isBounded.exists_pos_norm_lt
  obtain ⟨N,hN⟩:=exists_nat_gt R
  filter_upwards [eventually_ge_atTop N] with n hn
  intro w hw
  have hnn : (N:ℝ)≤n:=by exact_mod_cast hn
  have hRn : R<driftTorusRadius n:=by
    dsimp [driftTorusRadius]; have hh:=Nat.cast_nonneg (α:=ℝ) n;linarith
  have hspace : ‖w.2‖<driftTorusRadius n:=
    (norm_snd_le w).trans_lt ((hr w hw).trans hRn)
  have hx : |w.2.1|<driftTorusRadius n:=
    (show |w.2.1|≤‖w.2‖ by simpa only [Real.norm_eq_abs] using norm_fst_le w.2).trans_lt hspace
  have hy : |w.2.2|<driftTorusRadius n:=
    (show |w.2.2|≤‖w.2‖ by simpa only [Real.norm_eq_abs] using norm_snd_le w.2).trans_lt hspace
  obtain ⟨hx1,hx2⟩:=abs_lt.mp hx
  obtain ⟨hy1,hy2⟩:=abs_lt.mp hy
  exact ⟨⟨by dsimp;linarith,by dsimp;linarith⟩,⟨by dsimp;linarith,by dsimp;linarith⟩⟩

/-- Genuine weak identities of the concrete derivatives, eventually for
any fixed compact test. No boundary derivative of the zero extension occurs. -/
theorem periodicEntropyFamily_factor_test_eventually
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (δ : ℝ) (hδ : 0<δ) (φ : smoothCompactSpaceTimeTests) :
    ∀ᶠ n in atTop,
      (∫ w,d.periodicEntropyFamilyFactorDerivative hT lam hlam μ₀ n w*φ w
        ∂(volume.restrict (Icc δ d.T)).prod volume)=
      -(∫ w,d.periodicEntropyFamilyDensity hT lam hlam μ₀ n w*
        spaceTimeTestSpatialDerivative (0,1) φ w ∂(volume.restrict (Icc δ d.T)).prod volume) := by
  filter_upwards [compact_spaceTime_test_eventually_interior φ] with n hn
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  let g:=d.classicalScalarCurve hT n lam hlam μ₀
  have hsub : Icc δ d.T⊆Ioc 0 d.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hκ : volume.restrict (Icc δ d.T)≤activeTimeMeasure d.T:=
    Measure.restrict_mono hsub le_rfl
  apply (F.systems n).centered_factor_spaceTime_test (F.limit n) (F.dissipation n).Dy
    (F.dissipation n).wy (volume.restrict (Icc δ d.T))
    hκ φ
  intro w hw
  change w.2+((2*driftTorusRadius n)/2,(2*driftTorusRadius n)/2)∈
    Ioo 0 (2*driftTorusRadius n) ×ˢ Ioo 0 (2*driftTorusRadius n)
  simpa only [show (2*driftTorusRadius n)/2=driftTorusRadius n by ring] using hn w hw

/-- Uniform factor perspective energies on the whole space, obtained from
actual entropy estimates before extraction. The weight retains eta inverse. -/
theorem periodicEntropyFamily_uniform_centered_factor_energy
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
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<d.T) :
    let μ:=(volume.restrict (Icc δ d.T)).prod (volume : Measure (ℝ×ℝ))
    ∃ B : ℝ,0≤B ∧ ∀ n : ℕ,
      let pn:=d.periodicEntropyFamilyDensity hT lam hlam.le μ₀ n
      let Dn:=d.periodicEntropyFamilyFactorDerivative hT lam hlam.le μ₀ n
      let cn:=fun w=>(d.centeredPrimitiveWeight 2 n w)^2*pn w
      Integrable Dn μ ∧ Integrable cn μ ∧ (∀ᵐ w ∂μ,0≤cn w) ∧
      (∀ w,cn w=0→Dn w=0) ∧
      Integrable (fun w=>(Dn w)^2/cn w) μ ∧ (∫ w,(Dn w)^2/cn w ∂μ)≤B := by
  intro μ
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  obtain ⟨C,U,B,hC,hU,hB,he⟩:=d.periodicEntropyFamily_uniform_entropy
    hT lam hlam μ₀ hi₀ h K hK D DD hDm hDDm hb hsec δ hδ hδT
  refine ⟨B,hB,?_⟩
  intro n pn Dn cn
  have heq (w : ℝ×(ℝ×ℝ)) : (F.dissipation n).centeredFactorInverseDensity w=cn w:=
    d.periodicEntropyFamily_factor_weight hT lam hlam.le μ₀ n w
  obtain ⟨hDi,hci,hc0,hei,heb⟩ := (F.dissipation n).centered_factor_energy
    (d.classicalScalarCurve_profile hT n lam hlam.le μ₀) δ hδ hδT
  obtain ⟨H,ht,_,_,_,_,_,_,_,hEn⟩:=he n
  have heqfun : (F.dissipation n).centeredFactorInverseDensity=cn:=funext heq
  rw [heqfun] at hci hc0 hei heb
  exact ⟨hDi,hci,hc0,fun w hw=>(F.dissipation n).centeredFactorInverseDensity_zero w
    ((heq w).trans hw),hei,heb.trans hEn⟩

end OriginalLSVCoefficientValues
end
end LSV
