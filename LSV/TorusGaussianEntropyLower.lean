import LSV.TorusEntropyCoercivity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace TorusLSVData

/-- Relative entropy with a subprobability reference. The reference need
not be normalized separately on each growing factor domain. -/
theorem entropy_reference_lower (d : TorusLSVData) (W : ℝ → ℝ) (hW : Continuous W)
    (Z : ℝ) (hZ : 0<Z) (href : (∫ y in Icc 0 d.Ly, Real.exp (-W y))≤Z)
    (hm : (∫ x in Icc 0 d.Lx, d.q x)=1) :
    -rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*W y)-Real.log Z≤d.conditionalEntropy := by
  have hpoint (x y : ℝ) :
      d.p (x,y)-d.q x*Real.exp (-W y)/Z≤
        d.p (x,y)*d.zeta (x,y)+d.p (x,y)*W y+d.p (x,y)*Real.log Z := by
    have hh := entropy_pointwise_lower (d.p (x,y)) (d.q x) (Z*Real.exp (W y))
      (d.pp (x,y)) (d.q_pos x) (mul_pos hZ (Real.exp_pos _))
    rw [Real.log_mul (ne_of_gt hZ) (ne_of_gt (Real.exp_pos _)),Real.log_exp] at hh
    have he : d.q x/(Z*Real.exp (W y))=d.q x*Real.exp (-W y)/Z := by rw [Real.exp_neg]; ring
    rw [he] at hh
    change _≤d.p (x,y)*Real.log (d.p (x,y)/d.q x)+_ at hh
    dsimp only [TorusLSVData.zeta]
    nlinarith
  have hinner (x : ℝ) :
      0≤(∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))+
        (∫ y in Icc 0 d.Ly, d.p (x,y)*W y)+d.q x*Real.log Z := by
    have hiP := d.slice_integrable d.sp.continuous x
    have hiZ := d.slice_integrable (d.sp.mul d.smooth_zeta).continuous x
    have hiW : Integrable (fun y => d.p (x,y)*W y) (volume.restrict (Icc 0 d.Ly)) :=
      ((d.sp.continuous.comp (continuous_const.prodMk continuous_id)).mul hW).integrableOn_Icc
    have hiRef : Integrable (fun y => d.q x*Real.exp (-W y)/Z) (volume.restrict (Icc 0 d.Ly)) :=
      ((continuous_const.mul (Real.continuous_exp.comp hW.neg)).div_const Z).integrableOn_Icc
    have hh := integral_mono (hiP.sub hiRef) ((hiZ.add hiW).add (hiP.mul_const (Real.log Z))) (hpoint x)
    simp only [Pi.sub_apply,Pi.add_apply] at hh
    erw [integral_sub hiP hiRef,integral_add (hiZ.add hiW) (hiP.mul_const (Real.log Z)),
      integral_add hiZ hiW] at hh
    simp only [integral_div, integral_const_mul, integral_mul_const] at hh
    change d.q x-d.q x*(∫ y in Icc 0 d.Ly, Real.exp (-W y))/Z≤_ at hh
    have hsub : 0≤d.q x-d.q x*(∫ y in Icc 0 d.Ly, Real.exp (-W y))/Z := by
      have hr := (div_le_one hZ).mpr href
      have hp := mul_le_mul_of_nonneg_left hr (d.q_pos x).le
      rw [mul_one,← mul_div_assoc] at hp
      linarith
    exact hsub.trans hh
  have hiE : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))
      (volume.restrict (Icc 0 d.Lx)) := (smooth_marginal _ _ (d.sp.mul d.smooth_zeta)).continuous.integrableOn_Icc
  have hiW : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.p (x,y)*W y)
      (volume.restrict (Icc 0 d.Lx)) :=
    (continuous_parametric_integral_of_continuous (d.sp.continuous.mul (hW.comp continuous_snd)) isCompact_Icc).integrableOn_Icc
  have hiQ : Integrable (fun x => d.q x*Real.log Z) (volume.restrict (Icc 0 d.Lx)) :=
    (d.smooth_q.continuous.mul_const _).integrableOn_Icc
  have hb : 0 ≤ ∫ x in Icc 0 d.Lx,
      (∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y)) +
      (∫ y in Icc 0 d.Ly, d.p (x,y)*W y) + d.q x*Real.log Z :=
    integral_nonneg hinner
  have heq := integral_add (hiE.add hiW) hiQ
  simp only [Pi.add_apply] at heq
  rw [heq] at hb
  have heq2 := integral_add hiE hiW
  try simp only [Pi.add_apply] at heq2
  rw [heq2, integral_mul_const, hm, one_mul] at hb
  change 0≤d.conditionalEntropy+rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*W y)+Real.log Z at hb
  linarith
/-- A Gaussian reference gives a lower bound independent of the period,
with the factor second moment retained explicitly. -/
theorem entropy_gaussian_lower (d : TorusLSVData) (c : ℝ)
    (hm : (∫ x in Icc 0 d.Lx, d.q x)=1) :
    -rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*(y-c)^2)
      -Real.log (Real.sqrt Real.pi) ≤ d.conditionalEntropy := by
  have hi0 : Integrable (fun y : ℝ => Real.exp (-(y^2))) := by
    simpa using (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1))
  have hi : Integrable (fun y : ℝ => Real.exp (-((y-c)^2))) := hi0.comp_sub_right c
  have hfull : (∫ y : ℝ, Real.exp (-((y-c)^2)))=Real.sqrt Real.pi := by
    rw [integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(y^2))) c]
    simpa using (integral_gaussian (1:ℝ))
  have hbound : (∫ y in Icc 0 d.Ly, Real.exp (-((y-c)^2))) ≤ Real.sqrt Real.pi := by
    rw [← hfull]
    exact integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ (fun y => (Real.exp_pos _).le)) hi
  exact d.entropy_reference_lower (fun y => (y-c)^2)
    ((continuous_id.sub continuous_const).pow 2) (Real.sqrt Real.pi)
    (Real.sqrt_pos.mpr Real.pi_pos) hbound hm
end TorusLSVData
end
end LSV
