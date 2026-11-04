import LSV.TorusData

open MeasureTheory Set
open scoped ContDiff

namespace LSV.TorusLSVData

noncomputable section

theorem q_deriv (d : TorusLSVData) (x : ℝ) :
    deriv d.q x = marginal d.Ly (partialX d.p) x :=
  (marginal_derivative _ _ d.sp x).deriv

theorem f_formula (d : TorusLSVData) (x y : ℝ) :
    d.f (x,y) = partialX d.p (x,y)/d.p (x,y)-d.S x := by
  have hq := (d.smooth_q.differentiable (by simp) x).hasDerivAt
  have hi := log_quotient_derivative (fun s => d.p (s,y)) d.q
    (partialX d.p (x,y)) (deriv d.q x) x
    (smooth_slice_derivative_x _ d.sp x y) hq (d.pp (x,y)) (d.q_pos x)
  exact (smooth_slice_derivative_x _ d.smooth_zeta x y).unique hi

theorem g_formula (d : TorusLSVData) (x y : ℝ) :
    d.g (x,y) = partialY d.p (x,y)/d.p (x,y) := by
  have hi := log_quotient_derivative (fun s => d.p (x,s)) (fun _ => d.q x)
    (partialY d.p (x,y)) 0 y (smooth_slice_derivative_y _ d.sp x y)
    (hasDerivAt_const y (d.q x)) (d.pp (x,y)) (d.q_pos x)
  simpa only [g,zero_div,sub_zero] using (smooth_slice_derivative_y _ d.smooth_zeta x y).unique hi

theorem wp_tilt (d : TorusLSVData) (x y : ℝ) :
    d.w (x,y)*d.p (x,y) = d.q x*(d.V (x,y)*d.p (x,y)/d.r x) := by
  dsimp [w,M]
  field_simp
  <;> ring

theorem calibration_mass (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.w (x,y)*d.p (x,y)) = d.q x := by
  calc
    _ = ∫ y in Icc 0 d.Ly, d.q x*(d.V (x,y)*d.p (x,y)/d.r x) := by
      apply integral_congr_ae; filter_upwards [] with y; exact d.wp_tilt x y
    _ = d.q x*(d.r x/d.r x) := by
      rw [integral_const_mul,integral_div]; rfl
    _ = _ := by rw [div_self (ne_of_gt (d.r_pos x))]; ring

theorem mean_as_tilt (d : TorusLSVData) (F : ℝ × ℝ → ℝ) (x : ℝ) :
    marginal d.Ly (fun z => d.w z*d.p z*F z) x/d.q x =
      ∫ y in Icc 0 d.Ly, (d.V (x,y)*d.p (x,y)/d.r x)*F (x,y) := by
  have he : (fun y => d.w (x,y)*d.p (x,y)*F (x,y)) =
      (fun y => d.q x*((d.V (x,y)*d.p (x,y)/d.r x)*F (x,y))) := by
    funext y; rw [d.wp_tilt]; ring
  unfold marginal
  rw [he,integral_const_mul]
  field_simp [ne_of_gt (d.q_pos x)]

theorem log_M_deriv (d : TorusLSVData) (x : ℝ) :
    deriv d.M x/d.M x = d.m x+d.n x := by
  have hh := conditional_log_moment_derivative_smooth d.p d.V d.Ly x d.hLy
    d.sp d.sV d.pp d.pV
  simp only [intervalIntegral.integral_of_le (le_of_lt d.hLy),
    ← integral_Icc_eq_integral_Ioc] at hh
  have hm : d.m x = ∫ y in Icc 0 d.Ly,
      (d.V (x,y)*d.p (x,y)/d.r x)*
      (partialX d.p (x,y)/d.p (x,y)-
        marginal d.Ly (partialX d.p) x/d.q x) := by
    rw [m,d.mean_as_tilt]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [d.f_formula,S,d.q_deriv]
  have hn : d.n x = ∫ y in Icc 0 d.Ly,
      (d.V (x,y)*d.p (x,y)/d.r x)*(partialX d.V (x,y)/d.V (x,y)) :=
    d.mean_as_tilt d.ellX x
  have hreal : HasDerivAt (fun s => Real.log (d.M s)) (d.m x+d.n x) x := by
    rw [hm,hn]
    exact hh
  exact (((d.smooth_M.differentiable (by simp) x).hasDerivAt).log
    (ne_of_gt (d.M_pos x))).unique hreal

theorem price_first_derivative (d : TorusLSVData) (x y : ℝ) :
    partialX d.P (x,y)+d.P (x,y) =
      d.coeff x*(d.w (x,y)*d.p (x,y))+
      d.aw (x,y)*d.p (x,y)*(d.f (x,y)+d.ellX (x,y)-d.m x-d.n x) := by
  have hd := calibrated_price_derivative d.a (fun s => d.V (s,y))
    (fun s => d.p (s,y)) d.M (deriv d.a x) (partialX d.V (x,y))
    (partialX d.p (x,y)) (deriv d.M x) (d.q x) (deriv d.q x) x
    (ne_of_gt (d.pp (x,y))) (ne_of_gt (d.pV (x,y)))
    (ne_of_gt (d.M_pos x)) (ne_of_gt (d.q_pos x))
    ((d.sa.differentiable (by simp) x).hasDerivAt)
    (smooth_slice_derivative_x _ d.sV x y) (smooth_slice_derivative_x _ d.sp x y)
    ((d.smooth_M.differentiable (by simp) x).hasDerivAt)
  have he : (fun s => d.a s*d.V (s,y)*d.p (s,y)/d.M s) =
      (fun s => d.P (s,y)) := by funext s; dsimp [P,aw,w]; ring
  rw [he] at hd
  have hv := (smooth_slice_derivative_x _ d.smooth_P x y).unique hd
  rw [hv,d.log_M_deriv,d.f_formula]
  dsimp [P,aw,w,coeff,S,ellX]
  ring

theorem factor_first_derivative (d : TorusLSVData) (x y : ℝ) :
    partialY d.H (x,y) =
      2*d.eta y*deriv d.eta y*d.p (x,y)+(d.eta y)^2*partialY d.p (x,y) := by
  have he := (((d.seta.differentiable (by simp) y).hasDerivAt).pow 2).mul
    (smooth_slice_derivative_y _ d.sp x y)
  have hi := (smooth_slice_derivative_y _ d.smooth_H x y).unique he
  simpa using hi

theorem aw_eq_cV (d : TorusLSVData) (x y : ℝ) :
    d.aw (x,y) = (d.a x/d.M x)*d.V (x,y) := by dsimp [aw,w]; ring

theorem mixed_first_derivative (d : TorusLSVData) (x y : ℝ) :
    d.C (x,y) = Real.sqrt (d.aw (x,y))*d.p (x,y)*
      (d.rho (x,y)*d.eta y*d.g (x,y)+d.k (x,y)) := by
  have hi := mixed_coefficient_derivative (fun s => d.p (x,s))
    (fun s => d.V (x,s)) d.eta (fun s => d.rho (x,s))
    (partialY d.p (x,y)) (partialY d.V (x,y)) (deriv d.eta y)
    (partialY d.rho (x,y)) (d.a x/d.M x) y
    (div_pos (d.pa x) (d.M_pos x)) (d.pp (x,y)) (d.pV (x,y))
    (smooth_slice_derivative_y _ d.sp x y) (smooth_slice_derivative_y _ d.sV x y)
    ((d.seta.differentiable (by simp) y).hasDerivAt)
    (smooth_slice_derivative_y _ d.srho x y)
  have he : (fun s => d.rho (x,s)*d.eta s*Real.sqrt ((d.a x/d.M x)*d.V (x,s))*d.p (x,s)) =
      (fun s => d.C0 (x,s)) := by
    funext s
    dsimp [C0]
    rw [d.aw_eq_cV]
  rw [he] at hi
  have hval := (smooth_slice_derivative_y _ d.smooth_C0 x y).unique hi
  change partialY d.C0 (x,y) = _
  rw [hval,d.g_formula,d.aw_eq_cV]
  dsimp [k]
  ring

theorem raw_identity (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => d.zeta (x,y)*d.operator (x,y)) =
      -rectIntegral d.Lx d.Ly (fun x y => d.f (x,y)*d.X (x,y)) -
      rectIntegral d.Lx d.Ly (fun x y => d.g (x,y)*d.Y (x,y)) -
      rectIntegral d.Lx d.Ly (fun x y => d.f (x,y)*d.C (x,y)) :=
  smooth_divergence_entropy_pairing _ _ _ _ _ _ (le_of_lt d.hLx) (le_of_lt d.hLy)
    d.smooth_zeta d.smooth_X d.smooth_Y d.smooth_C
    d.per_zeta.1 d.per_zeta.2 d.per_X.1 d.per_Y.2 d.per_C.1

end
end LSV.TorusLSVData
