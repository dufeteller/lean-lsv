import LSV.ScalarW11Pointwise
import LSV.RectangleFisherL1
import LSV.PeriodicEntropyLowerBound

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A tangent bound for log; its comparison point can be shared by all
conditional fibres, avoiding any unproved conditional Jensen formula. -/
theorem log_tangent_upper (x R : ℝ) (hx : 0<x) (hR : 0<R) :
    Real.log x≤Real.log R+x/R-1 := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hR)
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hR)] at hh
  linarith

namespace TorusLSVData

def factorVariationSlice (d : TorusLSVData) (x : ℝ) : ℝ :=
  ∫ y in Icc 0 d.Ly, |partialY d.p (x,y)|

def inverseFactorMoment (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)/(d.eta y)^2)

def factorEnergy (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*(d.B (x,y))^2)

theorem factorVariationSlice_continuous (d : TorusLSVData) : Continuous d.factorVariationSlice :=
  continuous_parametric_integral_of_continuous (smooth_partialY _ d.sp).continuous.abs isCompact_Icc

theorem density_fibre_W11_bound (d : TorusLSVData) (x y : ℝ) (hy : y∈Icc 0 d.Ly) :
    d.p (x,y)≤d.q x/d.Ly+d.factorVariationSlice x := by
  exact scalar_interval_W11_bound (fun y => d.p (x,y)) (fun y => partialY d.p (x,y)) d.Ly y d.hLy
    (d.sp.continuous.comp (continuous_const.prodMk continuous_id))
    ((smooth_partialY _ d.sp).continuous.comp (continuous_const.prodMk continuous_id))
    (fun y => smooth_slice_derivative_y _ d.sp x y) hy

/-- Actual conditional entropy bound from FTC and a log tangent at a common
positive R. Integrability follows from compact smooth finite data. -/
theorem conditional_entropy_tangent_bound (d : TorusLSVData) (R : ℝ) (hR : 0<R)
    (hm : (∫ x in Icc 0 d.Lx, d.q x)=1) :
    d.conditionalEntropy≤Real.log R+1/(d.Ly*R)+d.factorGradientL1/R-1 := by
  have hpoint (x y : ℝ) (hy : y∈Icc 0 d.Ly) :
      d.p (x,y)*d.zeta (x,y)≤
        d.p (x,y)*(Real.log R+(1/d.Ly+d.factorVariationSlice x/d.q x)/R-1) := by
    have hpq := div_pos (d.pp (x,y)) (d.q_pos x)
    have hh := log_tangent_upper (d.p (x,y)/d.q x) R hpq hR
    have hw := (div_le_div_of_nonneg_right (d.density_fibre_W11_bound x y hy) (d.q_pos x).le)
    have hs : (d.q x/d.Ly+d.factorVariationSlice x)/d.q x=1/d.Ly+d.factorVariationSlice x/d.q x := by
      field_simp [ne_of_gt (d.q_pos x),ne_of_gt d.hLy] <;> ring
    rw [hs] at hw
    have hdiv := div_le_div_of_nonneg_right hw hR.le
    change d.p (x,y)*Real.log (d.p (x,y)/d.q x)≤_
    have hlog : Real.log (d.p (x,y)/d.q x)≤Real.log R+(1/d.Ly+d.factorVariationSlice x/d.q x)/R-1 := by linarith
    exact mul_le_mul_of_nonneg_left hlog (d.pp (x,y)).le
  have hinner (x : ℝ) :
      (∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))≤
        d.q x*Real.log R+d.q x/(d.Ly*R)+d.factorVariationSlice x/R-d.q x := by
    let C := Real.log R+(1/d.Ly+d.factorVariationSlice x/d.q x)/R-1
    have hiP := d.slice_integrable d.sp.continuous x
    have hiZ := d.slice_integrable (d.sp.mul d.smooth_zeta).continuous x
    have hh := integral_mono_ae hiZ (hiP.mul_const C)
      ((ae_restrict_mem measurableSet_Icc).mono (fun y hy => hpoint x y hy))
    rw [integral_mul_const] at hh
    change _≤d.q x*C at hh
    have he : d.q x*C=d.q x*Real.log R+d.q x/(d.Ly*R)+d.factorVariationSlice x/R-d.q x := by
      dsimp [C]; field_simp [ne_of_gt (d.q_pos x),ne_of_gt d.hLy,ne_of_gt hR] <;> ring
    rwa [he] at hh
  have hiE : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.p (x,y)*d.zeta (x,y))
      (volume.restrict (Icc 0 d.Lx)) := (smooth_marginal _ _ (d.sp.mul d.smooth_zeta)).continuous.integrableOn_Icc
  have hiQ : Integrable d.q (volume.restrict (Icc 0 d.Lx)) := d.smooth_q.continuous.integrableOn_Icc
  have hiV : Integrable d.factorVariationSlice (volume.restrict (Icc 0 d.Lx)) := d.factorVariationSlice_continuous.integrableOn_Icc
  have hiR : Integrable (fun x => d.q x*Real.log R+d.q x/(d.Ly*R)+d.factorVariationSlice x/R-d.q x)
      (volume.restrict (Icc 0 d.Lx)) :=
    (((hiQ.mul_const _).add (hiQ.div_const _)).add (hiV.div_const _)).sub hiQ
  have hh := integral_mono hiE hiR hinner
  erw [integral_sub (((hiQ.mul_const _).add (hiQ.div_const _)).add (hiV.div_const _)) hiQ,
    integral_add ((hiQ.mul_const _).add (hiQ.div_const _)) (hiV.div_const _),
    integral_add (hiQ.mul_const _) (hiQ.div_const _),integral_mul_const,integral_div,integral_div,hm] at hh
  simpa only [one_mul,one_div,factorVariationSlice,factorGradientL1,conditionalEntropy,rectIntegral] using hh

/-- Weighted factor variation uses the MOMENT of eta^-2, not its supremum.
This is the uniform coercivity mechanism required on expanding tori. -/
theorem factor_variation_weighted_bound (d : TorusLSVData) :
    d.factorGradientL1^2≤d.inverseFactorMoment*d.factorEnergy := by
  let f := fun z : ℝ × ℝ => (d.eta z.2)⁻¹
  let h := fun z : ℝ × ℝ => d.eta z.2*|partialY d.p z|/d.p z
  have hf : Continuous f := (d.seta.continuous.comp continuous_snd).inv₀ (fun z => ne_of_gt (d.peta z.2))
  have hh : Continuous h := (((d.seta.continuous.comp continuous_snd).mul (smooth_partialY _ d.sp).continuous.abs).div
    d.sp.continuous (fun z => ne_of_gt (d.pp z)))
  have hb := rectangle_weighted_cauchy_schwarz d.Lx d.Ly d.p f h d.sp.continuous hf hh (fun z => (d.pp z).le)
  have he0 : (fun x y => d.p (x,y)*f (x,y)*h (x,y))=(fun x y => |partialY d.p (x,y)|) := by
    funext x y; dsimp [f,h]; field_simp [ne_of_gt (d.pp (x,y)),ne_of_gt (d.peta y)]
  have he1 : (fun x y => d.p (x,y)*(f (x,y))^2)=(fun x y => d.p (x,y)/(d.eta y)^2) := by
    funext x y; dsimp [f]; ring
  have he2 : (fun x y => d.p (x,y)*(h (x,y))^2)=(fun x y => d.p (x,y)*(d.B (x,y))^2) := by
    funext x y; dsimp [h,TorusLSVData.B]; rw [d.g_formula]
    field_simp [ne_of_gt (d.pp (x,y))]; rw [sq_abs]
  rwa [he0,he1,he2] at hb

theorem inverseFactorMoment_nonnegative (d : TorusLSVData) : 0≤d.inverseFactorMoment := by
  apply integral_nonneg; intro x
  apply integral_nonneg; intro y
  exact div_nonneg (d.pp (x,y)).le (sq_nonneg _)

theorem factorEnergy_nonnegative (d : TorusLSVData) : 0≤d.factorEnergy := by
  apply integral_nonneg; intro x
  apply integral_nonneg; intro y
  exact mul_nonneg (d.pp (x,y)).le (sq_nonneg _)

theorem factorEnergy_le_dissipation (d : TorusLSVData) : d.factorEnergy≤d.dissipation := by
  have hA := d.sp.continuous.mul ((d.smooth_A.continuous.pow 2).add (d.smooth_B.continuous.pow 2))
  have hB := d.sp.continuous.mul (d.smooth_B.continuous.pow 2)
  exact rectIntegral_mono_on d.Lx d.Ly _ _ hB hA (fun z _ => by
    change d.p z*(d.B z)^2≤d.p z*((d.A z)^2+(d.B z)^2)
    nlinarith [mul_nonneg (d.pp z).le (sq_nonneg (d.A z))])

theorem entropy_exponential_coercivity (d : TorusLSVData)
    (hm : (∫ x in Icc 0 d.Lx, d.q x)=1) :
    Real.exp d.conditionalEntropy≤1/d.Ly+Real.sqrt (d.inverseFactorMoment*d.factorEnergy) := by
  let R := 1/d.Ly+Real.sqrt (d.inverseFactorMoment*d.factorEnergy)
  have hR : 0<R := add_pos_of_pos_of_nonneg (one_div_pos.mpr d.hLy) (Real.sqrt_nonneg _)
  have hV := d.factor_variation_weighted_bound
  have hVb : d.factorGradientL1≤Real.sqrt (d.inverseFactorMoment*d.factorEnergy) := by
    nlinarith [Real.sq_sqrt (mul_nonneg d.inverseFactorMoment_nonnegative d.factorEnergy_nonnegative),
      Real.sqrt_nonneg (d.inverseFactorMoment*d.factorEnergy)]
  have hb := d.conditional_entropy_tangent_bound R hR hm
  have hc : 1/(d.Ly*R)+d.factorGradientL1/R≤1 := by
    have he : 1/(d.Ly*R)+d.factorGradientL1/R=(1/d.Ly+d.factorGradientL1)/R  := by
      field_simp [ne_of_gt d.hLy,ne_of_gt hR] <;> ring
    rw [he]; exact (div_le_one hR).mpr (add_le_add (le_refl _) hVb)
  have he : d.conditionalEntropy≤Real.log R := by linarith
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hR)

/-- The threshold and moment budget are exactly those of the book. No
uniform lower bound on eta is an input. -/
theorem entropy_threshold_coercivity (d : TorusLSVData) (Q : ℝ)
    (hm : (∫ x in Icc 0 d.Lx, d.q x)=1) (hL : 1≤d.Ly)
    (hQ : d.inverseFactorMoment≤Q) (hE : Real.log 2≤d.conditionalEntropy) :
    Real.exp (2*d.conditionalEntropy)≤4*Q*d.dissipation := by
  have he := d.entropy_exponential_coercivity hm
  have h2 : 2≤Real.exp d.conditionalEntropy := by
    have hh := Real.exp_le_exp.mpr hE
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
    exact hh
  have hLinv : 1/d.Ly≤1 := (div_le_one d.hLy).mpr hL
  have hhalf : Real.exp d.conditionalEntropy/2≤Real.sqrt (d.inverseFactorMoment*d.factorEnergy) := by linarith
  have hsq := Real.sq_sqrt (mul_nonneg d.inverseFactorMoment_nonnegative d.factorEnergy_nonnegative)
  have hbound : (Real.exp d.conditionalEntropy)^2≤4*(d.inverseFactorMoment*d.factorEnergy) := by
    nlinarith [Real.exp_pos d.conditionalEntropy,Real.sqrt_nonneg (d.inverseFactorMoment*d.factorEnergy)]
  have hprod := mul_le_mul hQ d.factorEnergy_le_dissipation d.factorEnergy_nonnegative
    (d.inverseFactorMoment_nonnegative.trans hQ)
  have he2 : Real.exp (2*d.conditionalEntropy)=(Real.exp d.conditionalEntropy)^2 := by
    rw [show 2*d.conditionalEntropy=d.conditionalEntropy+d.conditionalEntropy by ring,Real.exp_add]
    ring
  rw [he2]
  nlinarith
end TorusLSVData
end
end LSV
