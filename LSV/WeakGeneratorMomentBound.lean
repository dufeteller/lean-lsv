import LSV.PeriodicGeneratorBounds

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A generator bound using only probability mass, calibrated variance
mass and the first absolute drift moment. The drift need not be bounded.
All integrability of the displayed generator is derived by domination. -/
theorem weak_generator_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (aw rho eta b u v w z : Ω → ℝ) (M aMax etaMax bMoment : ℝ)
    (hM : 0 ≤ M) (hEtaMax : 0 ≤ etaMax)
    (ha : Integrable aw μ) (hb : Integrable b μ)
    (haMoment : (∫ x, aw x ∂μ)≤aMax)
    (hbMoment : (∫ x, |b x| ∂μ)≤bMoment)
    (hmeas : AEStronglyMeasurable (fun x => u x*aw x+
      v x*(rho x*eta x*Real.sqrt (aw x))+w x*(eta x)^2+z x*b x) μ)
    (hcoeff : ∀ᵐ x ∂μ, 0≤aw x ∧ 0≤eta x ∧ eta x≤etaMax ∧ |rho x|≤1)
    (htest : ∀ᵐ x ∂μ, |u x|≤M ∧ |v x|≤M ∧ |w x|≤M/2 ∧ |z x|≤M) :
    Integrable (fun x => u x*aw x+v x*(rho x*eta x*Real.sqrt (aw x))+
      w x*(eta x)^2+z x*b x) μ ∧
    (∫ x, |u x*aw x+v x*(rho x*eta x*Real.sqrt (aw x))+
      w x*(eta x)^2+z x*b x| ∂μ)≤
      M*((1+etaMax/2)*aMax+etaMax/2+etaMax^2/2+bMoment) := by
  let G := fun x => u x*aw x+v x*(rho x*eta x*Real.sqrt (aw x))+
    w x*(eta x)^2+z x*b x
  let D := fun x => M*((1+etaMax/2)*aw x+(etaMax/2+etaMax^2/2)+|b x|)
  have hiD : Integrable D μ :=
    (((ha.const_mul (1+etaMax/2)).add (integrable_const _)).add hb.abs).const_mul M
  have hdom : ∀ᵐ x ∂μ, |G x|≤D x := by
    filter_upwards [hcoeff,htest] with x hc ht
    have hh := generator_flux_algebra_bound M etaMax |b x| 1 (aw x) (rho x)
      (eta x) (b x) (u x) (v x) (w x) (z x)
      hM hEtaMax (abs_nonneg _) zero_le_one hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
      le_rfl ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
    simpa only [G,D,mul_one,add_assoc] using hh
  have hiG : Integrable G μ := hiD.mono' hmeas
    (hdom.mono (fun x hx => by simpa only [Real.norm_eq_abs] using hx))
  refine ⟨hiG,?_⟩
  have hh := integral_mono_ae hiG.abs hiD hdom
  have he : (∫ x, D x ∂μ)=
      M*((1+etaMax/2)*(∫ x, aw x ∂μ)+(etaMax/2+etaMax^2/2)+(∫ x, |b x| ∂μ)) := by
    have hiA : Integrable (fun x => (1+etaMax/2)*aw x) μ := ha.const_mul _
    have hiC : Integrable (fun _ : Ω => etaMax/2+etaMax^2/2) μ := integrable_const _
    have hs := integral_add (hiA.add hiC) hb.abs
    have hs' := integral_add hiA hiC
    simp only [Pi.add_apply] at hs hs'
    dsimp only [D]
    rw [integral_const_mul,hs,hs',integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
  rw [he] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ hM
  have hAw := mul_le_mul_of_nonneg_left haMoment (by positivity : 0≤1+etaMax/2)
  linarith

end
end LSV
