import LSV.ScalarW11Pointwise

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace TorusLSVData

/-- The two-dimensional W1,1-to-L2 estimate is derived by applying FTC in
each coordinate and integrating the product of the resulting slice bounds. -/
theorem density_square_anisotropic (d : TorusLSVData) :
    rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y))^2) ≤
      ((rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))/d.Lx+d.priceGradientL1)*
      ((rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))/d.Ly+d.factorGradientL1) := by
  let A := fun y => (∫ x in Icc 0 d.Lx, d.p (x,y))/d.Lx+
    ∫ x in Icc 0 d.Lx, |partialX d.p (x,y)|
  let B := fun x => (∫ y in Icc 0 d.Ly, d.p (x,y))/d.Ly+
    ∫ y in Icc 0 d.Ly, |partialY d.p (x,y)|
  have hpc := d.sp.continuous
  have hxc := (smooth_partialX _ d.sp).continuous
  have hyc := (smooth_partialY _ d.sp).continuous
  have hA : Continuous A :=
    ((continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun y x => d.p (x,y)) (hpc.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc).div_const d.Lx).add
      (continuous_parametric_integral_of_continuous (μ:=volume)
        (f:=fun y x => |partialX d.p (x,y)|) (hxc.abs.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc)
  have hB : Continuous B :=
    ((continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun x y => d.p (x,y)) hpc isCompact_Icc).div_const d.Ly).add
      (continuous_parametric_integral_of_continuous (μ:=volume)
        (f:=fun x y => |partialY d.p (x,y)|) hyc.abs isCompact_Icc)
  have hA0 : ∀ y, 0≤A y := fun y => add_nonneg
    (div_nonneg (integral_nonneg (fun x => (d.pp (x,y)).le)) d.hLx.le)
    (integral_nonneg (fun x => abs_nonneg _))
  have hpA : ∀ x∈Icc 0 d.Lx, ∀ y, d.p (x,y)≤A y := by
    intro x hx y
    exact scalar_interval_W11_bound (fun x => d.p (x,y)) (fun x => partialX d.p (x,y)) d.Lx x d.hLx
      (hpc.comp (continuous_id.prodMk continuous_const)) (hxc.comp (continuous_id.prodMk continuous_const))
      (fun x => smooth_slice_derivative_x _ d.sp x y) hx
  have hpB : ∀ y∈Icc 0 d.Ly, ∀ x, d.p (x,y)≤B x := by
    intro y hy x
    exact scalar_interval_W11_bound (fun y => d.p (x,y)) (fun y => partialY d.p (x,y)) d.Ly y d.hLy
      (hpc.comp (continuous_const.prodMk continuous_id)) (hyc.comp (continuous_const.prodMk continuous_id))
      (fun y => smooth_slice_derivative_y _ d.sp x y) hy
  have hh := rectIntegral_mono_on d.Lx d.Ly (fun z => (d.p z)^2) (fun z => A z.2*B z.1)
    (hpc.pow 2) ((hA.comp continuous_snd).mul (hB.comp continuous_fst)) (by
      intro z hz
      have h := mul_le_mul (hpA z.1 hz.1 z.2) (hpB z.2 hz.2 z.1) (d.pp z).le (hA0 z.2)
      simpa only [pow_two] using h)
  have hAI : (∫ y in Icc 0 d.Ly, A y)=
      (rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))/d.Lx+d.priceGradientL1 := by
    rw [rectIntegral_swap d.Lx d.Ly (fun x y => d.p (x,y)) hpc,
      show d.priceGradientL1=rectIntegral d.Ly d.Lx (fun y x => |partialX d.p (x,y)|) from
        rectIntegral_swap d.Lx d.Ly _ hxc.abs]
    dsimp [A,rectIntegral]
    rw [integral_add ((continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun y x => d.p (x,y)) (hpc.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc).div_const d.Lx).integrableOn_Icc
      (continuous_parametric_integral_of_continuous (μ:=volume)
        (f:=fun y x => |partialX d.p (x,y)|) (hxc.abs.comp (continuous_snd.prodMk continuous_fst)) isCompact_Icc).integrableOn_Icc,
      integral_div]
  have hBI : (∫ x in Icc 0 d.Lx, B x)=
      (rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))/d.Ly+d.factorGradientL1 := by
    dsimp [B,rectIntegral,factorGradientL1]
    rw [integral_add ((continuous_parametric_integral_of_continuous (μ:=volume)
      (f:=fun x y => d.p (x,y)) hpc isCompact_Icc).div_const d.Ly).integrableOn_Icc
      (continuous_parametric_integral_of_continuous (μ:=volume)
        (f:=fun x y => |partialY d.p (x,y)|) hyc.abs isCompact_Icc).integrableOn_Icc,
      integral_div]
  have he : rectIntegral d.Lx d.Ly (fun x y => A y*B x)=
      (∫ y in Icc 0 d.Ly, A y)*(∫ x in Icc 0 d.Lx, B x) := by
    simp only [rectIntegral,integral_mul_const,integral_const_mul]
  rwa [he,hAI,hBI] at hh

/-- Under the actual probability constraint, Fisher supplies the square
moment with an explicit constant depending only on the rectangle. -/
theorem density_square_fisher (d : TorusLSVData)
    (hm : rectIntegral d.Lx d.Ly (fun x y => d.p (x,y))=1) :
    rectIntegral d.Lx d.Ly (fun x y => (d.p (x,y))^2) ≤
      2*(1/d.Lx+1/d.Ly)^2+4*(d.priceFisher+d.factorFisher) := by
  have hh := d.density_square_anisotropic
  rw [hm] at hh
  have hg := d.gradientL1_fisher
  rw [hm, mul_one] at hg
  have hx : 0≤d.priceGradientL1 := integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _))
  have hy : 0≤d.factorGradientL1 := integral_nonneg (fun x => integral_nonneg (fun y => abs_nonneg _))
  have ha : 0≤1/d.Lx := div_nonneg zero_le_one d.hLx.le
  have hb : 0≤1/d.Ly := div_nonneg zero_le_one d.hLy.le
  have hxy : (1/d.Lx+d.priceGradientL1)*(1/d.Ly+d.factorGradientL1) ≤
      (1/d.Lx+1/d.Ly+d.priceGradientL1+d.factorGradientL1)^2 := by nlinarith
  dsimp [gradientL1] at hg
  nlinarith [sq_nonneg ((1/d.Lx+1/d.Ly)-(d.priceGradientL1+d.factorGradientL1))]

end TorusLSVData
end
end LSV
