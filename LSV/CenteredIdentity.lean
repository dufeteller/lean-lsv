import LSV.ConditionalCentering

open MeasureTheory Set
open scoped ContDiff

namespace LSV.TorusLSVData

noncomputable section

def priceCore (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.aw z*d.p z*(d.f z-d.m z.1)^2+
  d.aw z*d.p z*(d.f z-d.m z.1)*(d.ellX z-d.n z.1)

def centeredCore (d : TorusLSVData) (z : ℝ × ℝ) : ℝ :=
  d.p z*(-(1/2:ℝ)*((d.A z)^2+2*d.rho z*d.A z*d.B z+(d.B z)^2)
    -d.A z*d.k z+d.B z*d.driftRem z.2
    -(1/2:ℝ)*d.aw z*(d.f z-d.m z.1)*(d.ellX z-d.n z.1))

theorem smooth_S (d : TorusLSVData) : ContDiff ℝ ∞ d.S :=
  (contDiff_infty_iff_deriv.mp d.smooth_q).2.div d.smooth_q (fun x => ne_of_gt (d.q_pos x))
theorem smooth_coeff (d : TorusLSVData) : ContDiff ℝ ∞ d.coeff :=
  ((contDiff_infty_iff_deriv.mp d.sa).2.add d.sa).add (d.sa.mul d.smooth_S)

theorem smooth_priceCore (d : TorusLSVData) : ContDiff ℝ ∞ d.priceCore := by
  have hf := d.smooth_f.sub (d.smooth_m.comp contDiff_fst)
  have hL := d.smooth_ellX.sub (d.smooth_n.comp contDiff_fst)
  exact ((d.smooth_aw.mul d.sp).mul (hf.pow 2)).add
    (((d.smooth_aw.mul d.sp).mul hf).mul hL)

theorem price_inner (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.f (x,y)*(partialX d.P (x,y)+d.P (x,y))) =
    (∫ y in Icc 0 d.Ly, d.priceCore (x,y))+d.coeff x*d.q x*d.m x := by
  have hT : Continuous (fun y => d.w (x,y)*d.p (x,y)) :=
    (d.smooth_w.mul d.sp).continuous.comp (continuous_const.prodMk continuous_id)
  have hF : Continuous (fun y => d.f (x,y)) :=
    d.smooth_f.continuous.comp (continuous_const.prodMk continuous_id)
  have hL : Continuous (fun y => d.ellX (x,y)) :=
    d.smooth_ellX.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := conditional_price_centering (fun y => d.w (x,y)*d.p (x,y))
    (fun y => d.f (x,y)) (fun y => d.ellX (x,y)) d.Ly (d.q x) (d.a x)
    (d.coeff x) (ne_of_gt (d.q_pos x)) hT hF hL (d.calibration_mass x)
  change (∫ y in Icc 0 d.Ly,
    d.f (x,y)*(d.coeff x*(d.w (x,y)*d.p (x,y))+
      d.a x*(d.w (x,y)*d.p (x,y))*(d.f (x,y)+d.ellX (x,y)-d.m x-d.n x))) =
    (∫ y in Icc 0 d.Ly,
      d.a x*(d.w (x,y)*d.p (x,y))*(d.f (x,y)-d.m x)^2+
        d.a x*(d.w (x,y)*d.p (x,y))*(d.f (x,y)-d.m x)*(d.ellX (x,y)-d.n x))+
          d.coeff x*d.q x*d.m x at hi
  calc
    _ = ∫ y in Icc 0 d.Ly,
        d.f (x,y)*(d.coeff x*(d.w (x,y)*d.p (x,y))+
          d.a x*(d.w (x,y)*d.p (x,y))*(d.f (x,y)+d.ellX (x,y)-d.m x-d.n x)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [d.price_first_derivative]
      dsimp [aw]
      ring
    _ = _ := by simpa only [priceCore,aw,mul_assoc] using hi

theorem price_pairing (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.f (x,y)*d.X (x,y)) =
      (1/2:ℝ)*rectIntegral d.Lx d.Ly (fun x y => d.priceCore (x,y))+
      (1/2:ℝ)*(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x) := by
  have he : rectIntegral d.Lx d.Ly (fun x y => d.f (x,y)*d.X (x,y)) =
      ∫ x in Icc 0 d.Lx, (marginal d.Ly d.priceCore x+d.coeff x*d.q x*d.m x)/2 := by
    unfold rectIntegral
    apply integral_congr_ae
    filter_upwards [] with x
    have hfun : (fun y => d.f (x,y)*d.X (x,y)) =
        (fun y => (d.f (x,y)*(partialX d.P (x,y)+d.P (x,y)))/2) := by
      funext y; dsimp [X]; ring
    rw [hfun,integral_div,d.price_inner]
    rfl
  have h1 : Integrable (marginal d.Ly d.priceCore) (volume.restrict (Icc 0 d.Lx)) :=
    (smooth_marginal _ _ d.smooth_priceCore).continuous.integrableOn_Icc
  have h2 : Integrable (fun x => d.coeff x*d.q x*d.m x) (volume.restrict (Icc 0 d.Lx)) :=
    ((d.smooth_coeff.mul d.smooth_q).mul d.smooth_m).continuous.integrableOn_Icc
  rw [he,integral_div,integral_add h1 h2]
  change (rectIntegral d.Lx d.Ly (fun x y => d.priceCore (x,y))+
    (∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x))/2 = _
  ring

theorem mixed_mass_zero (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.C (x,y)) = 0 := by
  have hi := integral_periodic_derivative (fun y => d.C0 (x,y)) (fun y => d.C (x,y))
    d.Ly 0 (d.per_C0.2 x) (smooth_slice_derivative_y _ d.smooth_C0 x)
    (d.smooth_C.continuous.comp (continuous_const.prodMk continuous_id))
  simpa only [zero_add,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (le_of_lt d.hLy)] using hi

theorem mixed_pairing (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.f (x,y)*d.C (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => (d.f (x,y)-d.m x)*d.C (x,y)) := by
  unfold rectIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  have h1 : Integrable (fun y => d.f (x,y)*d.C (x,y)) (volume.restrict (Icc 0 d.Ly)) :=
    ((d.smooth_f.mul d.smooth_C).continuous.comp
      (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have h2 : Integrable (fun y => d.m x*d.C (x,y)) (volume.restrict (Icc 0 d.Ly)) :=
    ((d.smooth_C.continuous.comp (continuous_const.prodMk continuous_id)).const_mul (d.m x)).integrableOn_Icc
  rw [show (fun y => (d.f (x,y)-d.m x)*d.C (x,y)) =
    (fun y => d.f (x,y)*d.C (x,y)-d.m x*d.C (x,y)) by funext y; ring,
    integral_sub h1 h2,integral_const_mul,d.mixed_mass_zero]
  ring

theorem factor_pointwise (d : TorusLSVData) (x y : ℝ) :
    -d.g (x,y)*d.Y (x,y) = d.p (x,y)*
      (-(1/2:ℝ)*(d.B (x,y))^2+d.B (x,y)*d.driftRem y) := by
  dsimp [Y,J,B,driftRem]
  rw [d.factor_first_derivative,d.g_formula]
  field_simp [ne_of_gt (d.pp (x,y)),ne_of_gt (d.peta y)]
  <;> ring

theorem centeredCore_pointwise (d : TorusLSVData) (x y : ℝ) :
    d.centeredCore (x,y) = -(1/2:ℝ)*d.priceCore (x,y)-
      d.g (x,y)*d.Y (x,y)-(d.f (x,y)-d.m x)*d.C (x,y) := by
  have hfac := d.factor_pointwise x y
  rw [show -(1/2:ℝ)*d.priceCore (x,y)-d.g (x,y)*d.Y (x,y)-
      (d.f (x,y)-d.m x)*d.C (x,y) =
      -(1/2:ℝ)*d.priceCore (x,y)+(-d.g (x,y)*d.Y (x,y))-
      (d.f (x,y)-d.m x)*d.C (x,y) by ring,hfac,d.mixed_first_derivative]
  dsimp [centeredCore,priceCore,A,B]
  simp only [mul_pow,Real.sq_sqrt (le_of_lt (d.aw_pos (x,y)))]
  ring

theorem centeredCore_integral (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) =
      -(1/2:ℝ)*rectIntegral d.Lx d.Ly (fun x y => d.priceCore (x,y)) -
      rectIntegral d.Lx d.Ly (fun x y => d.g (x,y)*d.Y (x,y)) -
      rectIntegral d.Lx d.Ly (fun x y => (d.f (x,y)-d.m x)*d.C (x,y)) := by
  have he : (fun x y => d.centeredCore (x,y)) =
      (fun x y => (-(1/2:ℝ)*d.priceCore (x,y)+(-1)*(d.g (x,y)*d.Y (x,y)))+
        (-1)*((d.f (x,y)-d.m x)*d.C (x,y))) := by
    funext x y
    rw [d.centeredCore_pointwise]
    ring
  have hp : Continuous (Function.uncurry (fun x y => -(1/2:ℝ)*d.priceCore (x,y))) :=
    d.smooth_priceCore.continuous.const_mul _
  have hy : Continuous (Function.uncurry (fun x y => (-1:ℝ)*(d.g (x,y)*d.Y (x,y)))) :=
    (d.smooth_g.mul d.smooth_Y).continuous.const_mul _
  have hc : Continuous (Function.uncurry
      (fun x y => (-1:ℝ)*((d.f (x,y)-d.m x)*d.C (x,y)))) :=
    ((d.smooth_f.sub (d.smooth_m.comp contDiff_fst)).mul d.smooth_C).continuous.const_mul _
  rw [he,rectIntegral_add d.Lx d.Ly
    (fun x y => -(1/2:ℝ)*d.priceCore (x,y)+(-1)*(d.g (x,y)*d.Y (x,y)))
    (fun x y => (-1)*((d.f (x,y)-d.m x)*d.C (x,y))) (hp.add hy) hc,
    rectIntegral_add d.Lx d.Ly (fun x y => -(1/2:ℝ)*d.priceCore (x,y))
      (fun x y => (-1)*(d.g (x,y)*d.Y (x,y))) hp hy,
    rectIntegral_const_mul,rectIntegral_const_mul,rectIntegral_const_mul]
  ring

/-- Complete centered static entropy identity from ONE primitive data set.
No score, conditional moment, regularity of M, integration by parts,
integrated flux identity or mean-zero condition is supplied as a premise.
The last scalar integral is ∫ Bm with B=q(a_x+a+aS), as in the book. -/
theorem centered_entropy_identity (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y)) =
      rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) -
      (1/2:ℝ)*(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x) := by
  have hraw := d.raw_identity
  rw [d.price_pairing,d.mixed_pairing] at hraw
  have hcore := d.centeredCore_integral
  linarith

/-- The divergence operator used in the proof is the book's actual
nonlinear Fokker--Planck operator, including its mixed second derivative. -/
theorem operator_fokker_planck (d : TorusLSVData) (x y : ℝ) :
    d.operator (x,y) =
      (partialX (partialX d.P) (x,y)+partialX d.P (x,y))/2+
      partialX (partialY d.C0) (x,y)+
      partialY (partialY d.H) (x,y)/2-partialY d.J (x,y) := by
  have hx : partialX d.X (x,y) =
      (partialX (partialX d.P) (x,y)+partialX d.P (x,y))/2 :=
    (smooth_slice_derivative_x _ d.smooth_X x y).unique
      (((smooth_slice_derivative_x _ (smooth_partialX _ d.smooth_P) x y).add
        (smooth_slice_derivative_x _ d.smooth_P x y)).div_const 2)
  have hy : partialY d.Y (x,y) =
      partialY (partialY d.H) (x,y)/2-partialY d.J (x,y) :=
    (smooth_slice_derivative_y _ d.smooth_Y x y).unique
      (((smooth_slice_derivative_y _ (smooth_partialY _ d.smooth_H) x y).div_const 2).sub
        (smooth_slice_derivative_y _ d.smooth_J x y))
  unfold operator
  rw [hx,hy]
  dsimp [C]
  ring

/-- Final statement with the second-order operator displayed explicitly.
This is the centered STATIC entropy identity, not a time chain rule or a
claim about weak solutions. Its only parameter is the primitive LSV data. -/
theorem centered_entropy_identity_expanded (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*
      ((partialX (partialX d.P) (x,y)+partialX d.P (x,y))/2+
        partialX (partialY d.C0) (x,y)+
        partialY (partialY d.H) (x,y)/2-partialY d.J (x,y))) =
      rectIntegral d.Lx d.Ly (fun x y => d.centeredCore (x,y)) -
      (1/2:ℝ)*(∫ x in Icc 0 d.Lx, d.coeff x*d.q x*d.m x) := by
  have he : (fun x y => d.zeta (x,y)*
      ((partialX (partialX d.P) (x,y)+partialX d.P (x,y))/2+
        partialX (partialY d.C0) (x,y)+
        partialY (partialY d.H) (x,y)/2-partialY d.J (x,y))) =
      (fun x y => d.zeta (x,y)*d.operator (x,y)) := by
    funext x y
    rw [d.operator_fokker_planck]
  rw [he]
  exact d.centered_entropy_identity

def u (d : TorusLSVData) (z : ℝ × ℝ) : ℝ := d.p z/d.q z.1

/-- Match M with the book's conditional-law definition. -/
theorem M_eq_conditional (d : TorusLSVData) (x : ℝ) :
    d.M x = ∫ y in Icc 0 d.Ly, d.V (x,y)*d.u (x,y) := by
  have he : (fun y => d.V (x,y)*d.u (x,y)) =
      (fun y => (d.V (x,y)*d.p (x,y))/d.q x) := by funext y; dsimp [u]; ring
  rw [he,integral_div]
  rfl

theorem m_eq_conditional (d : TorusLSVData) (x : ℝ) :
    d.m x = ∫ y in Icc 0 d.Ly, d.w (x,y)*d.f (x,y)*d.u (x,y) := by
  have he : (fun y => d.w (x,y)*d.f (x,y)*d.u (x,y)) =
      (fun y => (d.w (x,y)*d.p (x,y)*d.f (x,y))/d.q x) := by funext y; dsimp [u]; ring
  rw [he,integral_div]
  rfl

theorem n_eq_conditional (d : TorusLSVData) (x : ℝ) :
    d.n x = ∫ y in Icc 0 d.Ly, d.w (x,y)*d.ellX (x,y)*d.u (x,y) := by
  have he : (fun y => d.w (x,y)*d.ellX (x,y)*d.u (x,y)) =
      (fun y => (d.w (x,y)*d.p (x,y)*d.ellX (x,y))/d.q x) := by funext y; dsimp [u]; ring
  rw [he,integral_div]
  rfl

theorem conditional_mass_one (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.u (x,y)) = 1 := by
  change (∫ y in Icc 0 d.Ly, d.p (x,y)/d.q x) = 1
  rw [integral_div]
  change d.q x/d.q x = 1
  exact div_self (ne_of_gt (d.q_pos x))

theorem tilted_mass_one (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.w (x,y)*d.u (x,y)) = 1 := by
  have he : (fun y => d.w (x,y)*d.u (x,y)) =
      (fun y => (d.w (x,y)*d.p (x,y))/d.q x) := by funext y; dsimp [u]; ring
  rw [he,integral_div,d.calibration_mass,div_self (ne_of_gt (d.q_pos x))]

theorem variance_log_derivative_y (d : TorusLSVData) (x y : ℝ) :
    partialY (fun z => Real.log (d.V z)) (x,y) = partialY d.V (x,y)/d.V (x,y) :=
  (smooth_slice_derivative_y _ (d.sV.log (fun z => ne_of_gt (d.pV z))) x y).unique
    ((smooth_slice_derivative_y _ d.sV x y).log (ne_of_gt (d.pV (x,y))))

theorem variance_log_derivative_x (d : TorusLSVData) (x y : ℝ) :
    partialX (fun z => Real.log (d.V z)) (x,y) = d.ellX (x,y) :=
  (smooth_slice_derivative_x _ (d.sV.log (fun z => ne_of_gt (d.pV z))) x y).unique
    ((smooth_slice_derivative_x _ d.sV x y).log (ne_of_gt (d.pV (x,y))))

end
end LSV.TorusLSVData
