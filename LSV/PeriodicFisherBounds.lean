import LSV.FiniteGridUniformEnergy

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

def centeredPriceFisher (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)*(d.f (x,y))^2)
def priceFisher (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => (partialX d.p (x,y))^2/d.p (x,y))
def factorFisher (d : TorusLSVData) : ℝ :=
  rectIntegral d.Lx d.Ly (fun x y => (partialY d.p (x,y))^2/d.p (x,y))

/-- Conditional centering gives an unweighted variance estimate before any
Fisher integrability is asserted. All integrals are actual smooth torus ones. -/
theorem conditional_centered_square_expansion (d : TorusLSVData) (x : ℝ) :
    (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y)-d.m x)^2)=
      (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y))^2)+d.q x*(d.m x)^2 := by
  have he : (fun y => d.p (x,y)*(d.f (x,y)-d.m x)^2)=
      (fun y => d.p (x,y)*(d.f (x,y))^2-(2*d.m x)*(d.p (x,y)*d.f (x,y))+(d.m x)^2*d.p (x,y)) := by
    funext y; ring
  have h1 := d.slice_integrable (d.sp.mul (d.smooth_f.pow 2)).continuous x
  have h2 := (d.slice_integrable (d.sp.mul d.smooth_f).continuous x).const_mul (2*d.m x)
  have h3 := (d.slice_integrable d.sp.continuous x).const_mul ((d.m x)^2)
  have hsum : Integrable (fun y => d.p (x,y)*(d.f (x,y))^2-(2*d.m x)*(d.p (x,y)*d.f (x,y)))
      (volume.restrict (Icc 0 d.Ly)) := (h1.sub h2).congr (ae_of_all _ (fun y => rfl))
  rw [he,integral_add hsum h3,integral_sub h1 h2,integral_const_mul,integral_const_mul,
    d.score_mass_zero]
  change _ = _
  dsimp [q,marginal]
  ring

/-- The conditional inverse weight bound is derived from primitive variance
and inverse-variance bounds, without any bound on p or its derivatives. -/
theorem inverse_w_upper_on (d : TorusLSVData) (CV CI : ℝ) (hCV : 0 ≤ CV)
    (hV : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, d.V z ≤ CV)
    (hVi : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, (d.V z)⁻¹ ≤ CI)
    (z : ℝ × ℝ) (hz : z ∈ fundamentalRectangle d.Lx d.Ly) : (d.w z)⁻¹ ≤ CV*CI := by
  have hm := d.conditional_M_upper_on CV hV z.1 hz.1
  have hb := mul_le_mul hm (hVi z hz) (inv_nonneg.mpr (d.pV z).le) hCV
  convert hb using 1
  dsimp [w]
  rw [inv_div]
  ring

theorem conditional_fisher_bound (d : TorusLSVData) (CW : ℝ) (hCW : 0 ≤ CW)
    (hiw : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, (d.w z)⁻¹ ≤ CW)
    (x : ℝ) (hx : x ∈ Icc 0 d.Lx) :
    (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y))^2) ≤ CW*d.dxEnergy x := by
  have h0 := d.conditional_centered_square_expansion x
  have h1 : (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y))^2) ≤
      (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y)-d.m x)^2) := by
    rw [h0]
    exact le_add_of_nonneg_right (mul_nonneg (d.q_pos x).le (sq_nonneg _))
  have h2 : (∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y)-d.m x)^2) ≤ CW*d.dxEnergy x := by
    rw [dxEnergy,← integral_const_mul]
    apply integral_mono_ae
      (d.slice_integrable (d.sp.mul ((d.smooth_f.sub (d.smooth_m.comp contDiff_fst)).pow 2)).continuous x)
      ((d.slice_integrable ((d.smooth_w.mul d.sp).mul
        ((d.smooth_f.sub (d.smooth_m.comp contDiff_fst)).pow 2)).continuous x).const_mul CW)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have hw := hiw (x,y) ⟨hx,hy⟩
    have hp := d.w_pos (x,y)
    have hh := mul_le_mul_of_nonneg_right hw hp.le
    rw [inv_mul_cancel₀ (ne_of_gt hp)] at hh
    have hm := mul_le_mul_of_nonneg_right hh
      (mul_nonneg (d.pp (x,y)).le (sq_nonneg (d.f (x,y)-d.m x)))
    change d.p (x,y)*(d.f (x,y)-d.m x)^2 ≤ CW*(d.w (x,y)*d.p (x,y)*(d.f (x,y)-d.m x)^2)
    convert hm using 1 <;> ring
  exact h1.trans h2

/-- Centered dissipation controls the ordinary price-score energy on a
fixed uniformly elliptic torus. -/
theorem centeredPriceFisher_bound (d : TorusLSVData) (amin CW : ℝ)
    (ha : 0 < amin) (hCW : 0 ≤ CW)
    (hab : ∀ x ∈ Icc 0 d.Lx, amin ≤ d.a x)
    (hiw : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, (d.w z)⁻¹ ≤ CW) :
    d.centeredPriceFisher ≤ (CW/amin)*d.dissipation := by
  have hf (x : ℝ) (hx : x ∈ Icc 0 d.Lx) :
      amin*(∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y))^2) ≤
        CW*marginal d.Ly d.energyField x := by
    have h1 := d.conditional_fisher_bound CW hCW hiw x hx
    have h2 := d.price_energy_le x
    have hdx : 0 ≤ d.dxEnergy x := integral_nonneg (fun y => by
      exact mul_nonneg (mul_nonneg (d.w_pos (x,y)).le (d.pp (x,y)).le) (sq_nonneg _))
    have hA := hab x hx
    have hs1 := mul_le_mul_of_nonneg_left h1 ha.le
    have hs2 := mul_le_mul_of_nonneg_right hA (mul_nonneg hCW hdx)
    have hs3 := mul_le_mul_of_nonneg_left h2 hCW
    nlinarith
  have hh : amin*d.centeredPriceFisher ≤ CW*d.dissipation := by
    have hL : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.p (x,y)*(d.f (x,y))^2)
        (volume.restrict (Icc 0 d.Lx)) :=
      ((smooth_marginal _ _ (d.sp.mul (d.smooth_f.pow 2))).continuous).integrableOn_Icc
    have hR : Integrable (marginal d.Ly d.energyField) (volume.restrict (Icc 0 d.Lx)) :=
      (smooth_marginal d.Ly d.energyField d.smooth_energyField).continuous.integrableOn_Icc
    have hm := integral_mono_ae (hL.const_mul amin) (hR.const_mul CW)
      ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => hf x hx))
    rw [integral_const_mul,integral_const_mul] at hm
    exact hm
  have he : (CW/amin)*d.dissipation=CW*d.dissipation/amin := by ring
  rw [he]
  exact (le_div_iff₀ ha).mpr (by nlinarith)


/-- Undoing the scalar score costs only its known supremum bound and mass. -/
theorem priceFisher_le_centered (d : TorusLSVData) (CS : ℝ) (hCS : 0 ≤ CS)
    (hS : ∀ x ∈ Icc 0 d.Lx, |d.S x| ≤ CS) :
    d.priceFisher ≤ 2*d.centeredPriceFisher+
      (2*CS^2)*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := by
  have hpx := (smooth_partialX _ d.sp).continuous
  have hF : Continuous (fun z => (partialX d.p z)^2/d.p z) :=
    (hpx.pow 2).div d.sp.continuous (fun z => ne_of_gt (d.pp z))
  have hG1 : Continuous (fun z => 2*(d.p z*(d.f z)^2)) :=
    (d.sp.continuous.mul (d.smooth_f.continuous.pow 2)).const_mul 2
  have hG2 : Continuous (fun z => (2*CS^2)*d.p z) := d.sp.continuous.const_mul _
  have hh := rectIntegral_mono_on d.Lx d.Ly _ _ hF (hG1.add hG2) (fun z hz => by
    have hp := d.pp z
    have he : (partialX d.p z)^2/d.p z=d.p z*(d.f z+d.S z.1)^2 := by
      rw [d.f_formula]
      field_simp [ne_of_gt hp]
      <;> ring
    rw [he]
    have hs := hS z.1 hz.1
    have hs2 : (d.S z.1)^2 ≤ CS^2 := by
      have hm := mul_le_mul hs hs (abs_nonneg _) hCS
      nlinarith [sq_abs (d.S z.1)]
    have hsum : (d.f z+d.S z.1)^2 ≤ 2*(d.f z)^2+2*CS^2 := by
      nlinarith [sq_nonneg (d.f z-d.S z.1)]
    have hm := mul_le_mul_of_nonneg_left hsum hp.le
    change d.p z*(d.f z+d.S z.1)^2 ≤ 2*(d.p z*(d.f z)^2)+(2*CS^2)*d.p z
    convert hm using 1 <;> ring)
  change d.priceFisher ≤ rectIntegral d.Lx d.Ly (fun x y =>
    2*(d.p (x,y)*(d.f (x,y))^2)+(2*CS^2)*d.p (x,y)) at hh
  rw [rectIntegral_add d.Lx d.Ly (fun x y => 2*(d.p (x,y)*(d.f (x,y))^2))
    (fun x y => (2*CS^2)*d.p (x,y)) hG1 hG2,
    rectIntegral_const_mul,rectIntegral_const_mul] at hh
  exact hh

theorem priceFisher_bound (d : TorusLSVData) (amin CW CS : ℝ)
    (ha : 0 < amin) (hCW : 0 ≤ CW) (hCS : 0 ≤ CS)
    (hab : ∀ x ∈ Icc 0 d.Lx, amin ≤ d.a x)
    (hiw : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, (d.w z)⁻¹ ≤ CW)
    (hS : ∀ x ∈ Icc 0 d.Lx, |d.S x| ≤ CS) :
    d.priceFisher ≤ (2*CW/amin)*d.dissipation+
      (2*CS^2)*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := by
  have h1 := d.priceFisher_le_centered CS hCS hS
  have h2 := d.centeredPriceFisher_bound amin CW ha hCW hab hiw
  calc
    _ ≤ 2*d.centeredPriceFisher+(2*CS^2)*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := h1
    _ ≤ 2*((CW/amin)*d.dissipation)+(2*CS^2)*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) :=
      add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤2)) le_rfl
    _ = _ := by ring

/-- The factor Fisher estimate uses only a coefficient lower bound on the
fixed torus, never a lower bound on the density. -/
theorem factorFisher_bound (d : TorusLSVData) (etaMin : ℝ) (hEta : 0 < etaMin)
    (hetab : ∀ y ∈ Icc 0 d.Ly, etaMin ≤ d.eta y) :
    d.factorFisher ≤ d.dissipation/etaMin^2 := by
  have hpy := (smooth_partialY _ d.sp).continuous
  have hF : Continuous (fun z => etaMin^2*((partialY d.p z)^2/d.p z)) :=
    ((hpy.pow 2).div d.sp.continuous (fun z => ne_of_gt (d.pp z))).const_mul _
  have hh := rectIntegral_mono_on d.Lx d.Ly _ d.energyField hF d.smooth_energyField.continuous
    (fun z hz => by
      have hp := d.pp z
      have he : (partialY d.p z)^2/d.p z=d.p z*(d.g z)^2 := by
        rw [d.g_formula]
        field_simp [ne_of_gt hp]
      rw [he]
      have he1 := hetab z.2 hz.2
      have hs : etaMin^2 ≤ (d.eta z.2)^2 := by nlinarith [d.peta z.2]
      have hm := mul_le_mul_of_nonneg_right hs (mul_nonneg hp.le (sq_nonneg (d.g z)))
      dsimp [energyField,B]
      nlinarith [mul_nonneg hp.le (sq_nonneg (d.A z))])
  rw [rectIntegral_const_mul] at hh
  change etaMin^2*d.factorFisher ≤ d.dissipation at hh
  apply (le_div_iff₀ (sq_pos_of_pos hEta)).mpr
  nlinarith
end TorusLSVData
end
end LSV
