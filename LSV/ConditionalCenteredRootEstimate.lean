import LSV.ConditionalPowerMoments
import LSV.WeakConditionalFields
import LSV.RootWeightedIntegralEstimate

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A uniform elementary three-term bound, with no restriction r≥1. -/
theorem abs_three_term_rpow_le (a b c r : ℝ) (hr : 0≤r) :
    |a+b+c|^r≤(3:ℝ)^r*(|a|^r+|b|^r+|c|^r) := by
  let m := max (max |a| |b|) |c|
  have hm0 : 0≤m := (abs_nonneg a).trans ((le_max_left _ _).trans (le_max_left _ _))
  have ha : |a|≤m := (le_max_left _ _).trans (le_max_left _ _)
  have hb : |b|≤m := (le_max_right _ _).trans (le_max_left _ _)
  have hc : |c|≤m := le_max_right _ _
  have hs : |a+b+c|≤3*m := by
    have hh := abs_add_le (a+b) c
    have hh2 := abs_add_le a b
    linarith
  have hm : m^r≤|a|^r+|b|^r+|c|^r := by
    rcases le_total |a| |b| with hab|hab <;> rcases le_total (max |a| |b|) |c| with hbc|hbc
    · simp only [m,max_eq_right hbc]
      nlinarith [Real.rpow_nonneg (abs_nonneg a) r,Real.rpow_nonneg (abs_nonneg b) r,Real.rpow_nonneg (abs_nonneg c) r]
    · simp only [m,max_eq_left hbc,max_eq_right hab]
      nlinarith [Real.rpow_nonneg (abs_nonneg a) r,Real.rpow_nonneg (abs_nonneg b) r,Real.rpow_nonneg (abs_nonneg c) r]
    · simp only [m,max_eq_right hbc]
      nlinarith [Real.rpow_nonneg (abs_nonneg a) r,Real.rpow_nonneg (abs_nonneg b) r,Real.rpow_nonneg (abs_nonneg c) r]
    · simp only [m,max_eq_left hbc,max_eq_left hab]
      nlinarith [Real.rpow_nonneg (abs_nonneg a) r,Real.rpow_nonneg (abs_nonneg b) r,Real.rpow_nonneg (abs_nonneg c) r]
  calc
    _ ≤ (3*m)^r := Real.rpow_le_rpow (abs_nonneg _) hs hr
    _ = (3:ℝ)^r*m^r := Real.mul_rpow (by norm_num) hm0
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- Conditional Jensen for a signed field, derived from the actual density
p/q. No conditional expectation or contraction property is postulated. -/
theorem conditional_signed_mean_power_bound (p c : Y → ℝ) (q r : ℝ)
    (hq : 0<q) (hr : 1≤r) (hp : Integrable p ν)
    (hp0 : ∀ᵐ y ∂ν,0≤p y) (hm : (∫ y,p y ∂ν)=q)
    (hpc : Integrable (fun y => c y*p y) ν)
    (hpr : Integrable (fun y => |c y|^r*p y) ν) :
    q*|(∫ y,c y*p y ∂ν)/q|^r≤∫ y,|c y|^r*p y ∂ν := by
  have hiabs : Integrable (fun y => |c y| *p y) ν :=
    hpc.abs.congr (hp0.mono (fun y hy => by simp only [Pi.abs_apply,abs_mul,abs_of_nonneg hy]))
  have hj := conditional_mean_power_bound ν p (fun y => |c y|) q r hq hr hp hp0 hm
    (fun y => abs_nonneg _) hiabs hpr
  have habs : |∫ y,c y*p y ∂ν|≤∫ y,|c y| *p y ∂ν := by
    have hh := norm_integral_le_integral_norm (fun y => c y*p y) (μ:=ν)
    simp only [Real.norm_eq_abs] at hh
    exact hh.trans_eq (integral_congr_ae (hp0.mono (fun y hy => by dsimp; rw [abs_mul,abs_of_nonneg hy])))
  have hdiv : |(∫ y,c y*p y ∂ν)/q|≤(∫ y,|c y| *p y ∂ν)/q := by
    rw [abs_div,abs_of_pos hq]
    exact div_le_div_of_nonneg_right habs hq.le
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hdiv (by linarith)) hq.le).trans hj

/-- A variance-centered score recovers the raw score with an L^r cost
bounded by conditional averaging. The constant is independent of the
conditional mean and of any lower variance bound. -/
theorem centered_raw_score_fibre_bound
    (p σ : Y → ℝ) (q S m r : ℝ) (hq : 0<q) (hr : 1≤r)
    (hp : Integrable p ν) (hp0 : ∀ᵐ y ∂ν,0≤p y) (hmass : (∫ y,p y ∂ν)=q)
    (hσp : Integrable (fun y => σ y*p y) ν)
    (hmean : (∫ y,σ y*p y ∂ν)=q*S)
    (hσr : Integrable (fun y => |σ y|^r*p y) ν)
    (hcr : Integrable (fun y => |σ y-m|^r*p y) ν) :
    (∫ y,|σ y|^r*p y ∂ν)≤(3:ℝ)^r*(q*|S|^r+2*(∫ y,|σ y-m|^r*p y ∂ν)) := by
  have hcp : Integrable (fun y => (σ y-m)*p y) ν := by
    convert hσp.sub (hp.const_mul m) using 1
    ext y; simp only [Pi.sub_apply]; ring
  have hcmean : (∫ y,(σ y-m)*p y ∂ν)/q=S-m := by
    have he : (∫ y,(σ y-m)*p y ∂ν)=q*S-m*q := by
      calc
        _ = ∫ y,σ y*p y-m*p y ∂ν := by congr 1; ext y; ring
        _ = _ := by rw [integral_sub hσp (hp.const_mul m),integral_const_mul,hmean,hmass]
    rw [he]; field_simp
  have hj := conditional_signed_mean_power_bound ν p (fun y => σ y-m) q r hq hr hp hp0 hmass hcp hcr
  rw [hcmean] at hj
  have hbound : ∀ᵐ y ∂ν,|σ y|^r*p y≤
      (3:ℝ)^r*((|S|^r*p y+|σ y-m|^r*p y)+|S-m|^r*p y) := by
    filter_upwards [hp0] with y hy
    have hh := abs_three_term_rpow_le S (σ y-m) (-(S-m)) r (by linarith)
    have he : S+(σ y-m)+-(S-m)=σ y := by ring
    rw [he,abs_neg] at hh
    convert mul_le_mul_of_nonneg_right hh hy using 1 <;> ring
  have hi := ((hp.const_mul (|S|^r)).add hcr |>.add (hp.const_mul (|S-m|^r))).const_mul ((3:ℝ)^r)
  have hb := integral_mono_ae hσr hi hbound
  simp only [Pi.add_apply] at hi hb
  have hsum : Integrable (fun y => |S|^r*p y+|σ y-m|^r*p y) ν := (hp.const_mul _).add hcr
  rw [integral_const_mul,integral_add hsum (hp.const_mul _),
    integral_add (hp.const_mul _) hcr,integral_const_mul,integral_const_mul,hmass] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (by nlinarith [hj]) (by positivity))

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ] [SFinite ν]

/-- Weighted L^r contraction of the actual conditional mean. In particular
this avoids a square-moment estimate of that mean when 1<r<2. -/
theorem conditional_signed_mean_power_integral_bound
    (p c : X × Y → ℝ) (q : X → ℝ) (r : ℝ) (hr : 1≤r)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hqm : AEStronglyMeasurable q μ) (hq : ∀ᵐ x ∂μ,0<q x)
    (hm : ∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)=q x)
    (hpc : Integrable (fun z => c z*p z) (μ.prod ν))
    (hpr : Integrable (fun z => |c z|^r*p z) (μ.prod ν)) :
    Integrable (fun x => q x*|(∫ y,c (x,y)*p (x,y) ∂ν)/q x|^r) μ ∧
    (∫ x,q x*|(∫ y,c (x,y)*p (x,y) ∂ν)/q x|^r ∂μ)≤
      ∫ z,|c z|^r*p z ∂μ.prod ν := by
  have hmean := ae_real_div hpc.integral_prod_left.aestronglyMeasurable hqm
  have hpow := (hmean.aemeasurable.norm.pow_const r).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ,q x*|(∫ y,c (x,y)*p (x,y) ∂ν)/q x|^r≤
      ∫ y,|c (x,y)|^r*p (x,y) ∂ν := by
    filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hq,hm,
      hpc.prod_right_ae,hpr.prod_right_ae] with x hpx hpos hqx hmx hcx hrx
    exact conditional_signed_mean_power_bound ν (fun y => p (x,y)) (fun y => c (x,y))
      (q x) r hqx hr hpx hpos hmx hcx hrx
  have hi : Integrable (fun x => q x*|(∫ y,c (x,y)*p (x,y) ∂ν)/q x|^r) μ := by
    apply hpr.integral_prod_left.mono' (hqm.mul hpow)
    filter_upwards [hbound,hq] with x hx hqx
    simpa only [Pi.mul_apply,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hqx.le (Real.rpow_nonneg (abs_nonneg _) _))] using hx
  refine ⟨hi,?_⟩
  exact (integral_mono_ae hi hpr.integral_prod_left hbound).trans_eq (integral_prod _ hpr).symm

/-- Integrating the fibre bound preserves the original exponent and never
requires a bound on the conditional centering field m. -/
theorem centered_raw_score_integral_bound
    (p σ : X × Y → ℝ) (q S m : X → ℝ) (r : ℝ) (hr : 1≤r)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z)
    (hq : ∀ᵐ x ∂μ,0<q x) (hmass : ∀ᵐ x ∂μ,(∫ y,p (x,y) ∂ν)=q x)
    (hσp : Integrable (fun z => σ z*p z) (μ.prod ν))
    (hmean : ∀ᵐ x ∂μ,(∫ y,σ (x,y)*p (x,y) ∂ν)=q x*S x)
    (hσr : Integrable (fun z => |σ z|^r*p z) (μ.prod ν))
    (hcr : Integrable (fun z => |σ z-m z.1|^r*p z) (μ.prod ν))
    (hS : Integrable (fun x => q x*|S x|^r) μ) :
    (∫ z,|σ z|^r*p z ∂μ.prod ν)≤
      (3:ℝ)^r*((∫ x,q x*|S x|^r ∂μ)+2*(∫ z,|σ z-m z.1|^r*p z ∂μ.prod ν)) := by
  have hb : ∀ᵐ x ∂μ,(∫ y,|σ (x,y)|^r*p (x,y) ∂ν)≤
      (3:ℝ)^r*(q x*|S x|^r+2*(∫ y,|σ (x,y)-m x|^r*p (x,y) ∂ν)) := by
    filter_upwards [hp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,hq,hmass,
      hσp.prod_right_ae,hmean,hσr.prod_right_ae,hcr.prod_right_ae]
      with x hpx hpos hqx hmx hσx hmeanx hrx hcx
    exact centered_raw_score_fibre_bound ν (fun y => p (x,y)) (fun y => σ (x,y))
      (q x) (S x) (m x) r hqx hr hpx hpos hmx hσx hmeanx hrx hcx
  have hi := (hS.add (hcr.integral_prod_left.const_mul 2)).const_mul ((3:ℝ)^r)
  have hh := integral_mono_ae hσr.integral_prod_left hi hb
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add hS (hcr.integral_prod_left.const_mul 2),integral_const_mul] at hh
  rw [← integral_prod _ hσr,← integral_prod _ hcr] at hh
  exact hh

/-- The centered score is controlled by dissipation and the exact inverse
weight moment β=r/(2-r). -/
theorem weighted_centered_score_integral_bound
    (p w c : X × Y → ℝ) (r : ℝ) (hr : 0<r) (hr2 : r<2)
    (hp : ∀ᵐ z ∂μ.prod ν,0≤p z) (hw : ∀ᵐ z ∂μ.prod ν,0<w z)
    (hE : Integrable (fun z => p z*w z*(c z)^2) (μ.prod ν))
    (hM : Integrable (fun z => p z*(w z)^(-(r/(2-r)))) (μ.prod ν)) :
    Integrable (fun z => |c z|^r*p z) (μ.prod ν) ∧
    (∫ z,|c z|^r*p z ∂μ.prod ν)≤
      (∫ z,p z*w z*(c z)^2 ∂μ.prod ν)^(r/2)*
        (∫ z,p z*(w z)^(-(r/(2-r))) ∂μ.prod ν)^(1-r/2) := by
  have hi := integrable_weighted_score_power p w c r hr hr2 hp hw hE hM
  have he : (fun z => |c z|^r*p z)=ᵐ[μ.prod ν]
      (fun z => (p z*w z*(c z)^2)^(r/2)*(p z*(w z)^(-(r/(2-r))))^(1-r/2)) := by
    filter_upwards [hp,hw] with z hpz hwz
    rw [mul_comm]
    exact weighted_score_factorization _ _ _ _ hpz hwz hr hr2
  refine ⟨by simpa only [mul_comm] using hi,?_⟩
  rw [integral_congr_ae he]
  apply integral_weighted_geometric_mean_le _ _ (r/2) (by linarith) (by linarith) hE hM
  · exact (hp.and hw).mono (fun z hz => mul_nonneg (mul_nonneg hz.1 hz.2.le) (sq_nonneg _))
  · exact (hp.and hw).mono (fun z hz => mul_nonneg hz.1 (Real.rpow_nonneg hz.2.le _))

end
end LSV
