import LSV.CenteredIdentity
import LSV.Entropy

open MeasureTheory Set
open scoped ContDiff

namespace LSV.TorusLSVData
noncomputable section

/-- All integrability obligations below follow from continuity on a compact period. -/
theorem slice_integrable (d : TorusLSVData) {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) (x : ℝ) :
    Integrable (fun y => F (x,y)) (volume.restrict (Icc 0 d.Ly)) :=
  (hF.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc

theorem smooth_A (d : TorusLSVData) : ContDiff ℝ ∞ d.A :=
  (d.smooth_aw.sqrt (fun z => ne_of_gt (d.aw_pos z))).mul
    (d.smooth_f.sub (d.smooth_m.comp contDiff_fst))
theorem smooth_B (d : TorusLSVData) : ContDiff ℝ ∞ d.B :=
  (d.seta.comp contDiff_snd).mul d.smooth_g
 theorem smooth_k (d : TorusLSVData) : ContDiff ℝ ∞ d.k := by
  unfold k
  exact ((d.srho.mul ((contDiff_infty_iff_deriv.mp d.seta).2.comp contDiff_snd)).add
    ((d.seta.comp contDiff_snd).mul (smooth_partialY _ d.srho))).add
    (((d.srho.mul (d.seta.comp contDiff_snd)).div_const 2).mul
      ((smooth_partialY _ d.sV).div d.sV (fun z => ne_of_gt (d.pV z))))
theorem smooth_driftRem (d : TorusLSVData) : ContDiff ℝ ∞ d.driftRem :=
  (d.sb.div d.seta (fun y => ne_of_gt (d.peta y))).sub
    (contDiff_infty_iff_deriv.mp d.seta).2

def K (d : TorusLSVData) (x : ℝ) : ℝ :=
  (∫ y in Icc 0 d.Ly, d.p (x,y)/(d.w (x,y)))/d.q x-1

def dxEnergy (d : TorusLSVData) (x : ℝ) : ℝ :=
  ∫ y in Icc 0 d.Ly, d.w (x,y)*d.p (x,y)*(d.f (x,y)-d.m x)^2

def dissipation (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*((d.A (x,y))^2+(d.B (x,y))^2))
def sourceH (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*((d.k (x,y))^2+(d.driftRem y)^2))
def sourceJ (d : TorusLSVData) : ℝ :=
  ∫ x in Icc 0 d.Lx, d.q x*(d.coeff x)^2/d.a x*d.K x

def sourceHx (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.aw (x,y)*d.p (x,y)*(d.ellX (x,y)-d.n x)^2)

theorem score_mass_zero (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.p (x,y)*d.f (x,y)) = 0 := by
  have he : (fun y => d.p (x,y)*d.f (x,y)) =
      (fun y => partialX d.p (x,y)-d.S x*d.p (x,y)) := by
    funext y
    rw [d.f_formula]
    field_simp [ne_of_gt (d.pp (x,y))]
    <;> ring
  rw [he, integral_sub (d.slice_integrable (smooth_partialX _ d.sp).continuous x)
    ((d.slice_integrable d.sp.continuous x).const_mul (d.S x)), integral_const_mul]
  change marginal d.Ly (partialX d.p) x-d.S x*d.q x = 0
  rw [← d.q_deriv]
  dsimp [S]
  field_simp [ne_of_gt (d.q_pos x)]
  <;> ring

/-- Centering estimate, derived from the primitive density, not assumed. -/
theorem conditional_centering_estimates (d : TorusLSVData) (x : ℝ) :
    0 ≤ d.K x ∧ d.q x*(d.m x)^2 ≤ d.K x*d.dxEnergy x := by
  let μ := volume.restrict (Icc 0 d.Ly)
  have cp := d.sp.continuous
  have cw := d.smooth_w.continuous
  have cf := d.smooth_f.continuous
  have ciw : Continuous (fun z => (d.w z)⁻¹) := cw.inv₀ (fun z => ne_of_gt (d.w_pos z))
  have hcross : (fun y => (d.w (x,y)*d.p (x,y))*(d.f (x,y)-d.m x)*((d.w (x,y))⁻¹-1)) =
      (fun y => d.p (x,y)*d.f (x,y)-d.w (x,y)*d.p (x,y)*d.f (x,y)+
        d.m x*(d.w (x,y)*d.p (x,y)-d.p (x,y))) := by
    funext y
    field_simp [ne_of_gt (d.w_pos (x,y))]
    <;> ring
  have hbb : (fun y => (d.w (x,y)*d.p (x,y))*((d.w (x,y))⁻¹-1)^2) =
      (fun y => d.p (x,y)/(d.w (x,y))-2*d.p (x,y)+d.w (x,y)*d.p (x,y)) := by
    funext y
    field_simp [ne_of_gt (d.w_pos (x,y))]
    <;> ring
  have hf : Integrable (fun y => d.p (x,y)*d.f (x,y)) μ := d.slice_integrable (cp.mul cf) x
  have hwf : Integrable (fun y => d.w (x,y)*d.p (x,y)*d.f (x,y)) μ :=
    d.slice_integrable ((cw.mul cp).mul cf) x
  have hwp : Integrable (fun y => d.w (x,y)*d.p (x,y)) μ := d.slice_integrable (cw.mul cp) x
  have hp : Integrable (fun y => d.p (x,y)) μ := d.slice_integrable cp x
  have hcrossval : (∫ y, (d.w (x,y)*d.p (x,y))*(d.f (x,y)-d.m x)*
      ((d.w (x,y))⁻¹-1) ∂μ) = -d.q x*d.m x := by
    have hdiff : Integrable (fun y => d.p (x,y)*d.f (x,y)-d.w (x,y)*d.p (x,y)*d.f (x,y)) μ := hf.sub hwf
    have hsub : Integrable (fun y => d.w (x,y)*d.p (x,y)-d.p (x,y)) μ := hwp.sub hp
    rw [hcross,integral_add hdiff (hsub.const_mul (d.m x)),
      integral_sub hf hwf,integral_const_mul,integral_sub hwp hp]
    change (∫ y in Icc 0 d.Ly, d.p (x,y)*d.f (x,y))-
      marginal d.Ly (fun z => d.w z*d.p z*d.f z) x+
      d.m x*((∫ y in Icc 0 d.Ly, d.w (x,y)*d.p (x,y))-d.q x) = _
    rw [d.score_mass_zero,d.calibration_mass]
    dsimp [m]
    field_simp [ne_of_gt (d.q_pos x)]
    <;> ring
  have hbbval : (∫ y, (d.w (x,y)*d.p (x,y))*((d.w (x,y))⁻¹-1)^2 ∂μ) =
      d.q x*d.K x := by
    have hdiv : Integrable (fun y => d.p (x,y)/d.w (x,y)) μ :=
      d.slice_integrable (cp.div cw (fun z => ne_of_gt (d.w_pos z))) x
    have hdiff : Integrable (fun y => d.p (x,y)/d.w (x,y)-2*d.p (x,y)) μ := hdiv.sub (hp.const_mul 2)
    rw [hbb,integral_add hdiff hwp,
      integral_sub hdiv (hp.const_mul 2),integral_const_mul]
    change (∫ y in Icc 0 d.Ly, d.p (x,y)/d.w (x,y))-2*d.q x+
      (∫ y in Icc 0 d.Ly, d.w (x,y)*d.p (x,y)) = _
    rw [d.calibration_mass]
    dsimp [K]
    field_simp [ne_of_gt (d.q_pos x)]
    <;> ring
  have hcs := weighted_cauchy_schwarz (μ := μ)
    (fun y => d.w (x,y)*d.p (x,y)) (fun y => d.f (x,y)-d.m x)
    (fun y => (d.w (x,y))⁻¹-1)
    (Filter.Eventually.of_forall (fun y => le_of_lt (mul_pos (d.w_pos (x,y)) (d.pp (x,y)))))
    (d.slice_integrable ((cw.mul cp).mul ((cf.sub continuous_const).pow 2)) x)
    (d.slice_integrable (((cw.mul cp).mul (cf.sub continuous_const)).mul (ciw.sub continuous_const)) x)
    (d.slice_integrable ((cw.mul cp).mul ((ciw.sub continuous_const).pow 2)) x)
  rw [hcrossval,hbbval] at hcs
  change (-d.q x*d.m x)^2 ≤ d.dxEnergy x*(d.q x*d.K x) at hcs
  have hq := d.q_pos x
  have hnon : 0 ≤ ∫ y, (d.w (x,y)*d.p (x,y))*((d.w (x,y))⁻¹-1)^2 ∂μ :=
    integral_nonneg (fun y => mul_nonneg (le_of_lt (mul_pos (d.w_pos (x,y)) (d.pp (x,y)))) (sq_nonneg _))
  rw [hbbval] at hnon
  constructor
  · nlinarith
  · nlinarith [mul_pos hq hq]


theorem smooth_K (d : TorusLSVData) : ContDiff ℝ ∞ d.K :=
  ((smooth_marginal _ _ (d.sp.div d.smooth_w (fun z => ne_of_gt (d.w_pos z)))).div
    d.smooth_q (fun x => ne_of_gt (d.q_pos x))).sub contDiff_const

theorem smooth_dxEnergy (d : TorusLSVData) : ContDiff ℝ ∞ d.dxEnergy :=
  smooth_marginal _ _ ((d.smooth_w.mul d.sp).mul
    ((d.smooth_f.sub (d.smooth_m.comp contDiff_fst)).pow 2))

def energyField (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.p z*((d.A z)^2+(d.B z)^2)
def hField (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.p z*((d.k z)^2+(d.driftRem z.2)^2)
def hxField (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.aw z*d.p z*(d.ellX z-d.n z.1)^2

theorem smooth_energyField (d : TorusLSVData) : ContDiff ℝ ∞ d.energyField :=
  d.sp.mul ((d.smooth_A.pow 2).add (d.smooth_B.pow 2))
theorem smooth_hField (d : TorusLSVData) : ContDiff ℝ ∞ d.hField :=
  d.sp.mul ((d.smooth_k.pow 2).add ((d.smooth_driftRem.comp contDiff_snd).pow 2))
theorem smooth_hxField (d : TorusLSVData) : ContDiff ℝ ∞ d.hxField :=
  (d.smooth_aw.mul d.sp).mul ((d.smooth_ellX.sub (d.smooth_n.comp contDiff_fst)).pow 2)
theorem smooth_centeredCore (d : TorusLSVData) : ContDiff ℝ ∞ d.centeredCore := by
  unfold centeredCore
  have hQ : ContDiff ℝ ∞ (fun z => (d.A z)^2+2*d.rho z*d.A z*d.B z+(d.B z)^2) := ((d.smooth_A.pow 2).add
    (((contDiff_const.mul d.srho).mul d.smooth_A).mul d.smooth_B)).add (d.smooth_B.pow 2)
  exact d.sp.mul (((contDiff_const.mul hQ).sub (d.smooth_A.mul d.smooth_k)).add
    (d.smooth_B.mul (d.smooth_driftRem.comp contDiff_snd)) |>.sub
    ((((contDiff_const.mul d.smooth_aw).mul
      (d.smooth_f.sub (d.smooth_m.comp contDiff_fst))).mul
      (d.smooth_ellX.sub (d.smooth_n.comp contDiff_fst)))))

theorem marginal_remainder_bound (d : TorusLSVData) (α : ℝ) (hα : 0 < α) (x : ℝ) :
    -(d.coeff x*d.q x*d.m x)/2 ≤ α*(d.a x*d.dxEnergy x)/8+
      (d.q x*(d.coeff x)^2/d.a x*d.K x)/(2*α) := by
  have he := d.conditional_centering_estimates x
  have hd : 0 ≤ d.dxEnergy x := integral_nonneg (fun y =>
    mul_nonneg (le_of_lt (mul_pos (d.w_pos (x,y)) (d.pp (x,y)))) (sq_nonneg _))
  have hj : 0 ≤ d.q x*(d.coeff x)^2/d.a x*d.K x := by
    exact mul_nonneg (div_nonneg (mul_nonneg (le_of_lt (d.q_pos x)) (sq_nonneg _))
      (le_of_lt (d.pa x))) he.1
  have hsq : (-(d.coeff x*d.q x*d.m x))^2 ≤
      (d.a x*d.dxEnergy x)*(d.q x*(d.coeff x)^2/d.a x*d.K x) := by
    have hh := mul_le_mul_of_nonneg_left he.2
      (mul_nonneg (le_of_lt (d.q_pos x)) (sq_nonneg (d.coeff x)))
    have hr : (d.a x*d.dxEnergy x)*(d.q x*(d.coeff x)^2/d.a x*d.K x) =
        (d.q x*(d.coeff x)^2)*(d.K x*d.dxEnergy x) := by
      field_simp [ne_of_gt (d.pa x)]
      <;> ring
    rw [hr]
    nlinarith
  exact half_remainder_bound_of_square _ _ _ α
    (mul_nonneg (le_of_lt (d.pa x)) hd) hj hα hsq

theorem core_bound (d : TorusLSVData) (ρstar : ℝ) (hρ : ∀ z, |d.rho z| ≤ ρstar)
    (hα : 0 < 1-ρstar) (z : ℝ × ℝ) :
    d.centeredCore z ≤ -(1-ρstar)/4*d.energyField z+
      (2/(1-ρstar))*d.hField z+(1/(2*(1-ρstar)))*d.hxField z := by
  have hq := correlation_coercivity_uniform (d.rho z) ρstar (d.A z) (d.B z) (hρ z)
  have hk := entropy_young (d.A z) (-d.k z) (1-ρstar) hα
  have hb := entropy_young (d.B z) (d.driftRem z.2) (1-ρstar) hα
  have hc := entropy_young_half (d.A z)
    (-Real.sqrt (d.aw z)*(d.ellX z-d.n z.1)) (1-ρstar) hα
  have he : d.A z*(-Real.sqrt (d.aw z)*(d.ellX z-d.n z.1))/2 =
      -(1/2:ℝ)*d.aw z*(d.f z-d.m z.1)*(d.ellX z-d.n z.1) := by
    calc
      _ = -(1/2:ℝ)*(Real.sqrt (d.aw z))^2*(d.f z-d.m z.1)*(d.ellX z-d.n z.1) := by dsimp [A]; ring
      _ = _ := by rw [Real.sq_sqrt (le_of_lt (d.aw_pos z))]
  have hs : (-Real.sqrt (d.aw z)*(d.ellX z-d.n z.1))^2 =
      d.aw z*(d.ellX z-d.n z.1)^2 := by
    simp only [mul_pow,neg_sq,Real.sq_sqrt (le_of_lt (d.aw_pos z))]
  rw [he,hs] at hc
  have hi : -(1/2:ℝ)*((d.A z)^2+2*d.rho z*d.A z*d.B z+(d.B z)^2)-
      d.A z*d.k z+d.B z*d.driftRem z.2-
      (1/2:ℝ)*d.aw z*(d.f z-d.m z.1)*(d.ellX z-d.n z.1) ≤
      -(1-ρstar)/4*((d.A z)^2+(d.B z)^2)+
      (2/(1-ρstar))*((d.k z)^2+(d.driftRem z.2)^2)+
      (1/(2*(1-ρstar)))*(d.aw z*(d.ellX z-d.n z.1)^2) := by
    have hn := mul_nonneg (le_of_lt hα) (sq_nonneg (d.B z))
    field_simp at hk hb hc ⊢
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hi (le_of_lt (d.pp z))
  dsimp [centeredCore,energyField,hField,hxField]
  nlinarith only [hp]


theorem price_energy_le (d : TorusLSVData) (x : ℝ) :
    d.a x*d.dxEnergy x ≤ marginal d.Ly d.energyField x := by
  have he : d.a x*d.dxEnergy x = ∫ y in Icc 0 d.Ly, d.p (x,y)*(d.A (x,y))^2 := by
    rw [dxEnergy,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [] with y
    dsimp [A]
    rw [mul_pow,Real.sq_sqrt (le_of_lt (d.aw_pos (x,y)))]
    dsimp [aw]
    ring
  rw [he]
  exact integral_mono
    (d.slice_integrable (d.sp.mul (d.smooth_A.pow 2)).continuous x)
    (d.slice_integrable d.smooth_energyField.continuous x)
    (fun y => by dsimp [energyField]; nlinarith [mul_nonneg (le_of_lt (d.pp (x,y))) (sq_nonneg (d.B (x,y)))])

/-- Full static entropy inequality of the book, from the SAME primitive data.
Only the book's uniform correlation bound is added. All centering, Cauchy--Schwarz,
Young bounds, source integrability and flux identities are proved internally.
No probability normalisation is needed for this homogeneous inequality. -/
theorem centered_entropy_inequality (d : TorusLSVData) (ρstar : ℝ)
    (hρ : ∀ z, |d.rho z| ≤ ρstar) (hρstar : ρstar < 1) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y))+
      (1-ρstar)*d.dissipation/8 ≤
      (2*d.sourceH+d.sourceJ/2+d.sourceHx/2)/(1-ρstar) := by
  let α := 1-ρstar
  have hα : 0 < α := by dsimp [α]; linarith
  have hcore : rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) ≤
      -α/4*d.dissipation+(2/α)*d.sourceH+(1/(2*α))*d.sourceHx := by
    have hc : ContDiff ℝ ∞ (fun z => -α/4*d.energyField z+
        (2/α)*d.hField z+(1/(2*α))*d.hxField z) :=
      ((contDiff_const.mul d.smooth_energyField).add
        (contDiff_const.mul d.smooth_hField)).add (contDiff_const.mul d.smooth_hxField)
    have hl : Integrable (marginal d.Ly d.centeredCore) (volume.restrict (Icc 0 d.Lx)) :=
      (smooth_marginal d.Ly _ d.smooth_centeredCore).continuous.integrableOn_Icc
    have hr : Integrable (marginal d.Ly (fun z => -α/4*d.energyField z+
        (2/α)*d.hField z+(1/(2*α))*d.hxField z)) (volume.restrict (Icc 0 d.Lx)) :=
      (smooth_marginal d.Ly _ hc).continuous.integrableOn_Icc
    have hm := integral_mono hl hr
      (fun x => integral_mono
        (d.slice_integrable d.smooth_centeredCore.continuous x)
        (d.slice_integrable hc.continuous x)
        (fun y => d.core_bound ρstar hρ hα (x,y)))
    change rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) ≤
      rectIntegral d.Lx d.Ly (fun x y => -α/4*d.energyField (x,y)+
        (2/α)*d.hField (x,y)+(1/(2*α))*d.hxField (x,y)) at hm
    rw [rectIntegral_add d.Lx d.Ly
      (fun x y => -α/4*d.energyField (x,y)+(2/α)*d.hField (x,y))
      (fun x y => (1/(2*α))*d.hxField (x,y))
      ((d.smooth_energyField.continuous.const_mul _).add (d.smooth_hField.continuous.const_mul _))
      (d.smooth_hxField.continuous.const_mul _),
      rectIntegral_add d.Lx d.Ly (fun x y => -α/4*d.energyField (x,y))
        (fun x y => (2/α)*d.hField (x,y)) (d.smooth_energyField.continuous.const_mul _)
        (d.smooth_hField.continuous.const_mul _),
      rectIntegral_const_mul,rectIntegral_const_mul,rectIntegral_const_mul] at hm
    exact hm
  have hJfield : Continuous (fun x => d.q x*(d.coeff x)^2/d.a x*d.K x) :=
    (((d.smooth_q.mul (d.smooth_coeff.pow 2)).div d.sa
      (fun x => ne_of_gt (d.pa x))).mul d.smooth_K).continuous
  have hmar : -(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x)/2 ≤
      α*d.dissipation/8+d.sourceJ/(2*α) := by
    have hl : Integrable (fun x => -(d.coeff x*d.q x*d.m x)/2)
        (volume.restrict (Icc 0 d.Lx)) :=
      ((((d.smooth_coeff.mul d.smooth_q).mul d.smooth_m).continuous.neg).div_const 2).integrableOn_Icc
    have hr : Integrable (fun x => α*marginal d.Ly d.energyField x/8+
        (d.q x*(d.coeff x)^2/d.a x*d.K x)/(2*α))
        (volume.restrict (Icc 0 d.Lx)) :=
      ((((smooth_marginal d.Ly _ d.smooth_energyField).continuous.const_mul α).div_const 8).add
        (hJfield.div_const (2*α))).integrableOn_Icc
    have hm := integral_mono hl hr
      (fun x => le_trans (d.marginal_remainder_bound α hα x)
        (by have hh := mul_le_mul_of_nonneg_left (d.price_energy_le x) (le_of_lt hα); linarith))
    have hi1 : Integrable (fun x => α*marginal d.Ly d.energyField x/8)
        (volume.restrict (Icc 0 d.Lx)) :=
      (((smooth_marginal _ _ d.smooth_energyField).continuous.const_mul α).div_const 8).integrableOn_Icc
    have hi2 : Integrable (fun x => (d.q x*(d.coeff x)^2/d.a x*d.K x)/(2*α))
        (volume.restrict (Icc 0 d.Lx)) := (hJfield.div_const _).integrableOn_Icc
    rw [integral_div,integral_neg,integral_add hi1 hi2,integral_div,
      integral_const_mul,integral_div] at hm
    exact hm
  have hid := d.centered_entropy_identity
  have hsource : (2*d.sourceH+d.sourceJ/2+d.sourceHx/2)/α =
      (2/α)*d.sourceH+d.sourceJ/(2*α)+(1/(2*α))*d.sourceHx := by
    field_simp
    <;> ring
  change _ + α*d.dissipation/8 ≤ _
  rw [hsource]
  linarith


/-- Improved coercivity whenever the price dependence does not change the
conditional factor shape. In particular this covers V independent of x. -/
theorem core_bound_no_covariance (d : TorusLSVData) (ρstar : ℝ)
    (hρ : ∀ z, |d.rho z| ≤ ρstar) (hα : 0 < 1-ρstar)
    (hshape : ∀ z, d.ellX z = d.n z.1) (z : ℝ × ℝ) :
    d.centeredCore z ≤ -(3*(1-ρstar)/8)*d.energyField z+(2/(1-ρstar))*d.hField z := by
  have hq := correlation_coercivity_uniform (d.rho z) ρstar (d.A z) (d.B z) (hρ z)
  have hk := entropy_young (d.A z) (-d.k z) (1-ρstar) hα
  have hb := entropy_young (d.B z) (d.driftRem z.2) (1-ρstar) hα
  have hi : -(1/2:ℝ)*((d.A z)^2+2*d.rho z*d.A z*d.B z+(d.B z)^2)-
      d.A z*d.k z+d.B z*d.driftRem z.2 ≤
      -(3*(1-ρstar)/8)*((d.A z)^2+(d.B z)^2)+
      (2/(1-ρstar))*((d.k z)^2+(d.driftRem z.2)^2) := by
    field_simp at hk hb ⊢
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hi (le_of_lt (d.pp z))
  dsimp [centeredCore,energyField,hField]
  rw [hshape z,sub_self,mul_zero,sub_zero]
  nlinarith only [hp]

theorem centered_entropy_inequality_no_covariance (d : TorusLSVData) (ρstar : ℝ)
    (hρ : ∀ z, |d.rho z| ≤ ρstar) (hρstar : ρstar < 1)
    (hshape : ∀ z, d.ellX z = d.n z.1) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y))+
      (1-ρstar)*d.dissipation/4 ≤
      (2*d.sourceH+d.sourceJ/2)/(1-ρstar) := by
  let α := 1-ρstar
  have hα : 0 < α := by dsimp [α]; linarith
  have hcore : rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) ≤
      -(3*α/8)*d.dissipation+(2/α)*d.sourceH := by
    have hc : ContDiff ℝ ∞ (fun z => -(3*α/8)*d.energyField z+(2/α)*d.hField z) :=
      (contDiff_const.mul d.smooth_energyField).add (contDiff_const.mul d.smooth_hField)
    have hl : Integrable (marginal d.Ly d.centeredCore) (volume.restrict (Icc 0 d.Lx)) :=
      (smooth_marginal d.Ly _ d.smooth_centeredCore).continuous.integrableOn_Icc
    have hr : Integrable (marginal d.Ly (fun z => -(3*α/8)*d.energyField z+(2/α)*d.hField z))
        (volume.restrict (Icc 0 d.Lx)) := (smooth_marginal d.Ly _ hc).continuous.integrableOn_Icc
    have hm := integral_mono hl hr (fun x => integral_mono
      (d.slice_integrable d.smooth_centeredCore.continuous x)
      (d.slice_integrable hc.continuous x)
      (fun y => d.core_bound_no_covariance ρstar hρ hα hshape (x,y)))
    change rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) ≤
      rectIntegral d.Lx d.Ly (fun x y => -(3*α/8)*d.energyField (x,y)+(2/α)*d.hField (x,y)) at hm
    rw [rectIntegral_add d.Lx d.Ly (fun x y => -(3*α/8)*d.energyField (x,y))
      (fun x y => (2/α)*d.hField (x,y)) (d.smooth_energyField.continuous.const_mul _)
      (d.smooth_hField.continuous.const_mul _),rectIntegral_const_mul,rectIntegral_const_mul] at hm
    exact hm
  have hJfield : Continuous (fun x => d.q x*(d.coeff x)^2/d.a x*d.K x) :=
    (((d.smooth_q.mul (d.smooth_coeff.pow 2)).div d.sa
      (fun x => ne_of_gt (d.pa x))).mul d.smooth_K).continuous
  have hmar : -(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x)/2 ≤
      α*d.dissipation/8+d.sourceJ/(2*α) := by
    have hl : Integrable (fun x => -(d.coeff x*d.q x*d.m x)/2)
        (volume.restrict (Icc 0 d.Lx)) :=
      ((((d.smooth_coeff.mul d.smooth_q).mul d.smooth_m).continuous.neg).div_const 2).integrableOn_Icc
    have hr : Integrable (fun x => α*marginal d.Ly d.energyField x/8+
        (d.q x*(d.coeff x)^2/d.a x*d.K x)/(2*α))
        (volume.restrict (Icc 0 d.Lx)) :=
      ((((smooth_marginal d.Ly _ d.smooth_energyField).continuous.const_mul α).div_const 8).add
        (hJfield.div_const (2*α))).integrableOn_Icc
    have hm := integral_mono hl hr
      (fun x => le_trans (d.marginal_remainder_bound α hα x)
        (by have hh := mul_le_mul_of_nonneg_left (d.price_energy_le x) (le_of_lt hα); linarith))
    have hi1 : Integrable (fun x => α*marginal d.Ly d.energyField x/8)
        (volume.restrict (Icc 0 d.Lx)) :=
      (((smooth_marginal _ _ d.smooth_energyField).continuous.const_mul α).div_const 8).integrableOn_Icc
    have hi2 : Integrable (fun x => (d.q x*(d.coeff x)^2/d.a x*d.K x)/(2*α))
        (volume.restrict (Icc 0 d.Lx)) := (hJfield.div_const _).integrableOn_Icc
    rw [integral_div,integral_neg,integral_add hi1 hi2,integral_div,
      integral_const_mul,integral_div] at hm
    exact hm
  have hid := d.centered_entropy_identity
  have hsource : (2*d.sourceH+d.sourceJ/2)/α = (2/α)*d.sourceH+d.sourceJ/(2*α) := by
    field_simp
    <;> ring
  change _ + α*d.dissipation/4 ≤ _
  rw [hsource]
  linarith


/-- Price-independent variance implies zero shape covariance, by actual differentiation. -/
theorem shape_of_price_independent (d : TorusLSVData)
    (hv : ∀ x y, d.V (x,y) = d.V (0,y)) : ∀ z, d.ellX z = d.n z.1 := by
  have hL : ∀ z, d.ellX z = 0 := by
    intro z
    have hd := smooth_slice_derivative_x _ d.sV z.1 z.2
    have he : (fun x => d.V (x,z.2)) = (fun _ => d.V (0,z.2)) := funext (fun x => hv x z.2)
    rw [he] at hd
    have hz := hd.unique (hasDerivAt_const z.1 (d.V (0,z.2)))
    dsimp [ellX]
    rw [hz,zero_div]
  intro z
  have hn : d.n z.1 = 0 := by
    dsimp [n,marginal]
    simp only [hL,mul_zero,integral_zero,zero_div]
  rw [hL,hn]

theorem centered_entropy_inequality_price_independent (d : TorusLSVData) (ρstar : ℝ)
    (hρ : ∀ z, |d.rho z| ≤ ρstar) (hρstar : ρstar < 1)
    (hv : ∀ x y, d.V (x,y) = d.V (0,y)) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y))+
      (1-ρstar)*d.dissipation/4 ≤ (2*d.sourceH+d.sourceJ/2)/(1-ρstar) :=
  d.centered_entropy_inequality_no_covariance ρstar hρ hρstar (d.shape_of_price_independent hv)

end
end LSV.TorusLSVData
