import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- Centering by the actual weighted mean decreases the weighted square.
The zero-mass case is included, using the usual real-division convention. -/
theorem weak_weighted_centered_square_bound
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (F ell : Y→ℝ)
    (hpos : ∀ᵐy∂ν,0≤F y) (hF : Integrable F ν)
    (hFirst : Integrable (fun y=>F y*ell y) ν)
    (hSecond : Integrable (fun y=>(ell y)^2*F y) ν) :
    (∫y,(ell y-(∫z,F z*ell z ∂ν)/(∫z,F z ∂ν))^2*F y ∂ν)≤
      ∫y,(ell y)^2*F y ∂ν := by
  let q:=∫z,F z ∂ν
  let m:=∫z,F z*ell z ∂ν
  let n:=m/q
  by_cases hq:q=0
  · simp only [show (∫z,F z*ell z ∂ν)/(∫z,F z ∂ν)=0 by change m/q=0; rw [hq,div_zero],sub_zero,le_refl]
  have hn:n*q=m:=div_mul_cancel₀ m hq
  have hs : Integrable (fun y=>(ell y)^2*F y-(2*n)*(F y*ell y)) ν :=
    hSecond.sub (hFirst.const_mul (2*n))
  have he : (∫y,(ell y-n)^2*F y ∂ν)=
      (∫y,(ell y)^2*F y ∂ν)-(2*n)*m+n^2*q := by
    have hfun : (fun y=>(ell y-n)^2*F y)=
        (fun y=>(ell y)^2*F y-(2*n)*(F y*ell y)+n^2*F y) := by funext y;ring
    rw [hfun,integral_add hs (hF.const_mul (n^2)),
      integral_sub hSecond (hFirst.const_mul (2*n)),integral_const_mul,integral_const_mul]
  change (∫y,(ell y-n)^2*F y ∂ν)≤_
  rw [he,←hn]
  have hp:0≤n^2*q:=mul_nonneg (sq_nonneg _) (integral_nonneg_of_ae hpos)
  nlinarith

/-- Conditional-variance contraction for weak densities on an arbitrary
product measure. The centering field is the quotient of the actual fibre
integrals, including at zero marginal mass. No conditional identity is assumed. -/
theorem weak_conditional_centered_square_bound
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F ell : X×Y→ℝ) (a : X→ℝ) (amax : ℝ)
    (hpos : ∀ᵐz∂μ.prod ν,0≤F z) (hF : Integrable F (μ.prod ν))
    (hFirst : Integrable (fun z=>F z*ell z) (μ.prod ν))
    (hSecond : Integrable (fun z=>(ell z)^2*F z) (μ.prod ν))
    (ha : ∀ᵐx∂μ,0≤a x ∧ a x≤amax)
    (hFinal : Integrable (fun z=>a z.1*
      (ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/(∫y,F (z.1,y) ∂ν))^2*F z) (μ.prod ν)) :
    (∫z,a z.1*(ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/(∫y,F (z.1,y) ∂ν))^2*F z ∂μ.prod ν)≤
      amax*(∫z,(ell z)^2*F z ∂μ.prod ν) := by
  rw [integral_prod _ hFinal,integral_prod _ hSecond,←integral_const_mul]
  apply integral_mono_ae hFinal.integral_prod_left (hSecond.integral_prod_left.const_mul amax)
  filter_upwards [Measure.ae_ae_of_ae_prod hpos,hF.prod_right_ae,hFirst.prod_right_ae,
    hSecond.prod_right_ae,ha] with x hx hFx h1x h2x hax
  have hv:=weak_weighted_centered_square_bound ν (fun y=>F (x,y)) (fun y=>ell (x,y)) hx hFx h1x h2x
  have he : (∫y,a x*(ell (x,y)-(∫v,F (x,v)*ell (x,v) ∂ν)/(∫v,F (x,v) ∂ν))^2*F (x,y) ∂ν)=
      a x*(∫y,(ell (x,y)-(∫v,F (x,v)*ell (x,v) ∂ν)/(∫v,F (x,v) ∂ν))^2*F (x,y) ∂ν) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun y=>by ring)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hv hax.1).trans
    (mul_le_mul_of_nonneg_right hax.2 (integral_nonneg_of_ae (hx.mono (fun y hy=>mul_nonneg (sq_nonneg _) hy))))

/-- The same estimate with an already identified marginal density. Equality
with the actual fibre mass is used only almost everywhere. -/
theorem weak_conditional_centered_square_bound_of_marginal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (F ell : X×Y→ℝ) (q a : X→ℝ) (amax : ℝ)
    (hpos : ∀ᵐz∂μ.prod ν,0≤F z) (hF : Integrable F (μ.prod ν))
    (hFirst : Integrable (fun z=>F z*ell z) (μ.prod ν))
    (hSecond : Integrable (fun z=>(ell z)^2*F z) (μ.prod ν))
    (hm : (fun x=>∫y,F (x,y) ∂ν)=ᵐ[μ]q)
    (ha : ∀ᵐx∂μ,0≤a x ∧ a x≤amax)
    (hFinal : Integrable (fun z=>a z.1*
      (ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/q z.1)^2*F z) (μ.prod ν)) :
    (∫z,a z.1*(ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/q z.1)^2*F z ∂μ.prod ν)≤
      amax*(∫z,(ell z)^2*F z ∂μ.prod ν) := by
  have he : (fun z : X×Y=>a z.1*(ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/q z.1)^2*F z)=ᵐ[μ.prod ν]
      (fun z=>a z.1*(ell z-(∫y,F (z.1,y)*ell (z.1,y) ∂ν)/(∫y,F (z.1,y) ∂ν))^2*F z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hm] with z hz
    rw [hz]
  rw [integral_congr_ae he]
  exact weak_conditional_centered_square_bound μ ν F ell a amax hpos hF hFirst hSecond ha (hFinal.congr he)

end
end LSV
