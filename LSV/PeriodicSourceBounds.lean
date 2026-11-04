import LSV.FiniteResidualEntropyBound

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

def fundamentalRectangle (Lx Ly : ℝ) : Set (ℝ × ℝ) := Icc 0 Lx ×ˢ Icc 0 Ly

/-- Monotonicity only needs inequalities on the actual integration domain. -/
theorem rectIntegral_mono_on (Lx Ly : ℝ) (F G : ℝ × ℝ → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ w ∈ fundamentalRectangle Lx Ly, F w ≤ G w) :
    rectIntegral Lx Ly (fun x y => F (x,y)) ≤ rectIntegral Lx Ly (fun x y => G (x,y)) := by
  have hIF : Integrable (fun x => ∫ y in Icc 0 Ly, F (x,y)) (volume.restrict (Icc 0 Lx)) :=
    (continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => F (x,y)) hF isCompact_Icc).integrableOn_Icc
  have hIG : Integrable (fun x => ∫ y in Icc 0 Ly, G (x,y)) (volume.restrict (Icc 0 Lx)) :=
    (continuous_parametric_integral_of_continuous (μ := volume) (f := fun x y => G (x,y)) hG isCompact_Icc).integrableOn_Icc
  apply integral_mono_ae hIF hIG
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  apply integral_mono_ae
    (hF.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
    (hG.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  exact hFG (x,y) ⟨hx,hy⟩

/-- Compact coefficient bounds are DERIVED, not new assumptions on the
original model or on a varying family of densities. -/
theorem exists_rectangle_abs_bound (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ fundamentalRectangle Lx Ly, |F w| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨|C|,abs_nonneg _,fun w hw => (hC w hw).trans (le_abs_self _)⟩

theorem conditional_mean_abs_bound_on (Ly : ℝ) (F L : ℝ → ℝ) (Q C : ℝ)
    (hF : Continuous F) (hL : Continuous L) (hF0 : ∀ y, 0 ≤ F y)
    (hQ : 0 < Q) (hmass : (∫ y in Icc 0 Ly, F y)=Q)
    (hC : ∀ y ∈ Icc 0 Ly, |L y| ≤ C) :
    |(∫ y in Icc 0 Ly, F y*L y)/Q| ≤ C := by
  have hnorm : |∫ y in Icc 0 Ly, F y*L y| ≤ ∫ y in Icc 0 Ly, |F y*L y| :=
    by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := volume.restrict (Icc 0 Ly)) (fun y => F y*L y)
  have hb : (∫ y in Icc 0 Ly, |F y*L y|) ≤ ∫ y in Icc 0 Ly, C*F y := by
    apply integral_mono_ae (hF.mul hL).abs.integrableOn_Icc (hF.const_mul C).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change |F y*L y| ≤ C*F y
    rw [abs_mul,abs_of_nonneg (hF0 y)]
    nlinarith [mul_le_mul_of_nonneg_left (hC y hy) (hF0 y)]
  rw [integral_const_mul,hmass] at hb
  rw [abs_div,abs_of_pos hQ]
  exact (div_le_iff₀ hQ).mpr (hnorm.trans hb)

namespace TorusLSVData

theorem conditional_M_upper_on (d : TorusLSVData) (CV : ℝ)
    (hV : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, d.V w ≤ CV)
    (x : ℝ) (hx : x ∈ Icc 0 d.Lx) : d.M x ≤ CV := by
  have hb : (∫ y in Icc 0 d.Ly, d.V (x,y)*d.p (x,y)) ≤
      ∫ y in Icc 0 d.Ly, CV*d.p (x,y) := by
    apply integral_mono_ae (d.slice_integrable (d.sV.mul d.sp).continuous x)
      ((d.slice_integrable d.sp.continuous x).const_mul CV)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    exact mul_le_mul_of_nonneg_right (hV (x,y) ⟨hx,hy⟩) (d.pp (x,y)).le
  rw [integral_const_mul] at hb
  exact (div_le_iff₀ (d.q_pos x)).mpr hb

theorem inverse_variance_moment_upper_on (d : TorusLSVData) (CI : ℝ)
    (hV : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, (d.V w)⁻¹ ≤ CI)
    (x : ℝ) (hx : x ∈ Icc 0 d.Lx) :
    (∫ y in Icc 0 d.Ly, d.p (x,y)/d.V (x,y))/d.q x ≤ CI := by
  have hcont : Continuous (fun w => d.p w/d.V w) := d.sp.continuous.div d.sV.continuous (fun w => ne_of_gt (d.pV w))
  have hb : (∫ y in Icc 0 d.Ly, d.p (x,y)/d.V (x,y)) ≤
      ∫ y in Icc 0 d.Ly, CI*d.p (x,y) := by
    apply integral_mono_ae (d.slice_integrable hcont x)
      ((d.slice_integrable d.sp.continuous x).const_mul CI)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simpa only [div_eq_mul_inv,mul_comm] using
      mul_le_mul_of_nonneg_right (hV (x,y) ⟨hx,hy⟩) (d.pp (x,y)).le
  rw [integral_const_mul] at hb
  exact (div_le_iff₀ (d.q_pos x)).mpr hb

theorem conditional_K_upper_on (d : TorusLSVData) (CV CI : ℝ) (hCV : 0 ≤ CV)
    (hV : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, d.V w ≤ CV)
    (hVi : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, (d.V w)⁻¹ ≤ CI)
    (x : ℝ) (hx : x ∈ Icc 0 d.Lx) : d.K x ≤ CV*CI := by
  have hm := d.conditional_M_upper_on CV hV x hx
  have hi := d.inverse_variance_moment_upper_on CI hVi x hx
  have hi0 : 0 ≤ (∫ y in Icc 0 d.Ly, d.p (x,y)/d.V (x,y))/d.q x := by
    apply div_nonneg _ (d.q_pos x).le
    exact integral_nonneg (fun y => (div_pos (d.pp (x,y)) (d.pV (x,y))).le)
  have he : d.K x+1 = d.M x*((∫ y in Icc 0 d.Ly, d.p (x,y)/d.V (x,y))/d.q x) := by
    have hf : (fun y => d.p (x,y)/d.w (x,y)) =
        (fun y => d.M x*(d.p (x,y)/d.V (x,y))) := by
      funext y
      dsimp [w]
      field_simp [ne_of_gt (d.pV (x,y)),ne_of_gt (d.M_pos x)]
    dsimp [K]
    rw [hf,integral_const_mul]
    ring
  have hb := mul_le_mul hm hi hi0 hCV
  rw [← he] at hb
  linarith

theorem conditional_n_abs_upper_on (d : TorusLSVData) (CL : ℝ)
    (hL : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, |d.ellX w| ≤ CL)
    (x : ℝ) (hx : x ∈ Icc 0 d.Lx) : |d.n x| ≤ CL :=
  conditional_mean_abs_bound_on d.Ly (fun y => d.w (x,y)*d.p (x,y))
    (fun y => d.ellX (x,y)) (d.q x) CL
    ((d.smooth_w.mul d.sp).continuous.comp (continuous_const.prodMk continuous_id))
    (d.smooth_ellX.continuous.comp (continuous_const.prodMk continuous_id))
    (fun y => (mul_pos (d.w_pos (x,y)) (d.pp (x,y))).le)
    (d.q_pos x) (d.calibration_mass x) (fun y hy => hL (x,y) ⟨hx,hy⟩)

/-- The H source only uses the fixed coefficient envelope and actual mass. -/
theorem sourceH_upper_on (d : TorusLSVData) (CH : ℝ)
    (hH : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, (d.k w)^2+(d.driftRem w.2)^2 ≤ CH) :
    d.sourceH ≤ CH*(∫ x in Icc 0 d.Lx, d.q x) := by
  have hb := rectIntegral_mono_on d.Lx d.Ly
    (fun w => d.p w*((d.k w)^2+(d.driftRem w.2)^2)) (fun w => CH*d.p w)
    (d.sp.continuous.mul ((d.smooth_k.continuous.pow 2).add ((d.smooth_driftRem.continuous.comp continuous_snd).pow 2)))
    (d.sp.continuous.const_mul CH)
    (fun w hw => by nlinarith [mul_le_mul_of_nonneg_left (hH w hw) (d.pp w).le])
  rw [rectIntegral_const_mul] at hb
  exact hb

/-- Uniform bound for the score source, using only compact V and inverse-V
bounds and the scalar marginal's coefficient field. -/
theorem sourceJ_upper_on (d : TorusLSVData) (CV CI CJ : ℝ)
    (hCV : 0 ≤ CV) (hCJ : 0 ≤ CJ)
    (hV : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, d.V w ≤ CV)
    (hVi : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, (d.V w)⁻¹ ≤ CI)
    (hJ : ∀ x ∈ Icc 0 d.Lx, (d.coeff x)^2/d.a x ≤ CJ) :
    d.sourceJ ≤ (CJ*(CV*CI))*(∫ x in Icc 0 d.Lx, d.q x) := by
  have hcont : Continuous (fun x => d.q x*(d.coeff x)^2/d.a x*d.K x) :=
    ((d.smooth_q.continuous.mul (d.smooth_coeff.continuous.pow 2)).div d.sa.continuous
      (fun x => ne_of_gt (d.pa x))).mul d.smooth_K.continuous
  have hb : (∫ x in Icc 0 d.Lx, d.q x*(d.coeff x)^2/d.a x*d.K x) ≤
      ∫ x in Icc 0 d.Lx, (CJ*(CV*CI))*d.q x := by
    apply integral_mono_ae hcont.integrableOn_Icc
      (d.smooth_q.continuous.const_mul _).integrableOn_Icc
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have hk := d.conditional_K_upper_on CV CI hCV hV hVi x hx
    have hprod := mul_le_mul (hJ x hx) hk (d.conditional_centering_estimates x).1 hCJ
    have hmul := mul_le_mul_of_nonneg_left hprod (d.q_pos x).le
    convert hmul using 1 <;> ring
  rw [integral_const_mul] at hb
  exact hb

/-- The price-dependent covariance source is uniformly controlled by the
calibrated marginal, not by a bound on the candidate joint density. -/
theorem sourceHx_upper_on (d : TorusLSVData) (CA CL : ℝ) (hCA : 0 ≤ CA) (hCL : 0 ≤ CL)
    (ha : ∀ x ∈ Icc 0 d.Lx, d.a x ≤ CA)
    (hL : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, |d.ellX w| ≤ CL) :
    d.sourceHx ≤ (CA*(4*CL^2))*(∫ x in Icc 0 d.Lx, d.q x) := by
  have hb := rectIntegral_mono_on d.Lx d.Ly
    (fun w => d.aw w*d.p w*(d.ellX w-d.n w.1)^2)
    (fun w => (CA*(4*CL^2))*(d.w w*d.p w))
    (((d.smooth_aw.mul d.sp).mul ((d.smooth_ellX.sub (d.smooth_n.comp contDiff_fst)).pow 2)).continuous)
    ((d.smooth_w.mul d.sp).continuous.const_mul _)
    (fun w hw => by
      have hn := d.conditional_n_abs_upper_on CL hL w.1 hw.1
      have hsub : |d.ellX w-d.n w.1| ≤ 2*CL := by
        have ht : |d.ellX w-d.n w.1| ≤ |d.ellX w|+|d.n w.1| := by
          simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (d.ellX w) 0 (d.n w.1)
        linarith [hL w hw]
      have hs : (d.ellX w-d.n w.1)^2 ≤ 4*CL^2 := by
        have hsq := (sq_le_sq₀ (abs_nonneg (d.ellX w-d.n w.1)) (by positivity : 0 ≤ 2*CL)).mpr hsub
        nlinarith [sq_abs (d.ellX w-d.n w.1)]
      have hF : 0 ≤ d.w w*d.p w := (mul_pos (d.w_pos w) (d.pp w)).le
      have hp := mul_le_mul (ha w.1 hw.1) hs (sq_nonneg _) hCA
      have hm := mul_le_mul_of_nonneg_right hp hF
      dsimp [aw]
      convert hm using 1 <;> ring)
  rw [rectIntegral_const_mul] at hb
  have he : rectIntegral d.Lx d.Ly (fun x y => d.w (x,y)*d.p (x,y)) = ∫ x in Icc 0 d.Lx, d.q x := by
    unfold rectIntegral
    apply integral_congr_ae
    exact ae_of_all _ d.calibration_mass
  rw [he] at hb
  exact hb
end TorusLSVData
end
end LSV
