import LSV.PeriodicGaussianKernel
import LSV.PeriodicMeasureConvolution
import LSV.FiniteEntropyParametrization
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Product Gaussian kernel on the rectangle, shifted to the centred-coordinate
convention of the book. Independence is used only for the added Gaussian noises. -/
def initialGaussianKernel (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε) :
    SmoothPeriodicField ℝ Lx Ly where
  value := fun z => periodicGaussian Lx ε (z.1-Lx/2)*periodicGaussian Ly ε (z.2-Ly/2)
  smooth := ((periodicGaussian_smooth Lx ε hx he).comp (contDiff_fst.sub contDiff_const)).mul
    ((periodicGaussian_smooth Ly ε hy he).comp (contDiff_snd.sub contDiff_const))
  shift_x := by
    intro z
    dsimp
    rw [show z.1+Lx-Lx/2=(z.1-Lx/2)+Lx by ring,
      periodicGaussian_periodic Lx ε hx (z.1-Lx/2)]
    simp
  shift_y := by
    intro z
    dsimp
    rw [show z.2+Ly-Ly/2=(z.2-Ly/2)+Ly by ring,
      periodicGaussian_periodic Ly ε hy (z.2-Ly/2)]
    simp

/-- The actual joint initial density. The input is an arbitrary initial
probability law, including a point mass or a dependent joint law. -/
def gaussianInitialDensity (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ℝ × ℝ → ℝ :=
  (initialGaussianKernel Lx Ly ε hx hy he).mixture (μ₀ : Measure (ℝ × ℝ))

def gaussianInitialMarginal (L ε : ℝ) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (x : ℝ) : ℝ :=
  ∫ u, periodicGaussian L ε (x-u.1-L/2) ∂(μ₀ : Measure (ℝ × ℝ))

theorem gaussianInitialDensity_smooth (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    ContDiff ℝ ∞ (gaussianInitialDensity Lx Ly ε hx hy he μ₀) :=
  (initialGaussianKernel Lx Ly ε hx hy he).mixture_smooth hx hy _

theorem gaussianInitialDensity_positive (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (z : ℝ × ℝ) :
    0 < gaussianInitialDensity Lx Ly ε hx hy he μ₀ z := by
  let K := initialGaussianKernel Lx Ly ε hx hy he
  have hpos (u : ℝ × ℝ) : 0 < K.value (z-u) :=
    mul_pos (periodicGaussian_positive Lx ε hx he _) (periodicGaussian_positive Ly ε hy he _)
  apply (integral_pos_iff_support_of_nonneg (fun u => (hpos u).le)
    (K.translated_integrable hx hy (μ₀ : Measure (ℝ × ℝ)) z)).mpr
  have hs : Function.support (fun u => K.value (z-u))=Set.univ := by
    ext u
    exact iff_of_true (hpos u).ne' (Set.mem_univ u)
  simp [hs]

theorem gaussianInitialDensity_periodic (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    PeriodicXY (gaussianInitialDensity Lx Ly ε hx hy he μ₀) Lx Ly := by
  constructor
  · intro y x
    simpa only [Prod.mk_add_mk, add_zero, gaussianInitialDensity] using
      (initialGaussianKernel Lx Ly ε hx hy he).mixture_shift_x (μ₀ : Measure (ℝ × ℝ)) (x,y)
  · intro x y
    simpa only [Prod.mk_add_mk, add_zero, gaussianInitialDensity] using
      (initialGaussianKernel Lx Ly ε hx hy he).mixture_shift_y (μ₀ : Measure (ℝ × ℝ)) (x,y)

/-- Integrating out the factor gives the Gaussian regularisation of the
ORIGINAL price marginal, even when the initial joint law is dependent. -/
theorem gaussianInitialDensity_marginal (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    marginal Ly (gaussianInitialDensity Lx Ly ε hx hy he μ₀)=gaussianInitialMarginal Lx ε μ₀ := by
  funext x
  let K := initialGaussianKernel Lx Ly ε hx hy he
  obtain ⟨C,_,hC⟩ := K.bounded hx hy
  have hi : Integrable (fun w : ℝ × (ℝ × ℝ) => K.value ((x,w.1)-w.2))
      ((volume.restrict (Icc 0 Ly)).prod (μ₀ : Measure (ℝ × ℝ))) := by
    apply (integrable_const C).mono'
      (K.smooth.continuous.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs, Function.comp_apply] using hC ((x,w.1)-w.2))
  change (∫ y in Icc 0 Ly, ∫ u, K.value ((x,y)-u) ∂(μ₀ : Measure (ℝ × ℝ)))=_
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [] with u
  dsimp [K,initialGaussianKernel]
  rw [integral_const_mul]
  have hm := periodicGaussian_shift_mass Ly ε (u.2+Ly/2) hy he
  simp_rw [show ∀ y : ℝ, y-u.2-Ly/2=y-(u.2+Ly/2) by intro y; ring]
  rw [hm,mul_one]

theorem gaussianInitialMarginal_smooth (L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ContDiff ℝ ∞ (gaussianInitialMarginal L ε μ₀) := by
  rw [← gaussianInitialDensity_marginal L L ε hL hL he μ₀]
  exact smooth_marginal L _ (gaussianInitialDensity_smooth L L ε hL hL he μ₀)

theorem gaussianInitialMarginal_mass (L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (∫ x in Icc 0 L, gaussianInitialMarginal L ε μ₀ x)=1 := by
  let K : SmoothPeriodicField ℝ L L := {
    value := fun z => periodicGaussian L ε (z.1-L/2)
    smooth := (periodicGaussian_smooth L ε hL he).comp (contDiff_fst.sub contDiff_const)
    shift_x := by
      intro z
      dsimp
      rw [show z.1+L-L/2=(z.1-L/2)+L by ring, periodicGaussian_periodic L ε hL]
    shift_y := by intro z; simp }
  obtain ⟨C,_,hC⟩ := K.bounded hL hL
  have hi : Integrable (fun w : ℝ × (ℝ × ℝ) => periodicGaussian L ε (w.1-w.2.1-L/2))
      ((volume.restrict (Icc 0 L)).prod (μ₀ : Measure (ℝ × ℝ))) := by
    apply (integrable_const C).mono'
      ((periodicGaussian_smooth L ε hL he).continuous.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ (fun w => hC (w.1-w.2.1,0))
  unfold gaussianInitialMarginal
  rw [integral_integral_swap hi]
  have hm (u : ℝ × ℝ) : (∫ x in Icc 0 L, periodicGaussian L ε (x-u.1-L/2))=1 := by
    simp_rw [show ∀ x : ℝ, x-u.1-L/2=x-(u.1+L/2) by intro x; ring]
    exact periodicGaussian_shift_mass L ε (u.1+L/2) hL he
  simp_rw [hm]
  simp

theorem gaussianInitialDensity_mass (Lx Ly ε : ℝ) (hx : 0 < Lx) (hy : 0 < Ly)
    (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    rectIntegral Lx Ly (fun x y => gaussianInitialDensity Lx Ly ε hx hy he μ₀ (x,y))=1 := by
  change (∫ x in Icc 0 Lx, marginal Ly (gaussianInitialDensity Lx Ly ε hx hy he μ₀) x)=1
  rw [gaussianInitialDensity_marginal]
  exact gaussianInitialMarginal_mass Lx ε hx he μ₀

/-- The finite Fourier construction's initial data are now concrete. -/
def PeriodicLSVCoefficients.gaussianInitialData (c : PeriodicLSVCoefficients)
    (ε : ℝ) (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : TorusLSVData where
  Lx := c.Lx
  Ly := c.Ly
  hLx := c.hLx
  hLy := c.hLy
  p := gaussianInitialDensity c.Lx c.Ly ε c.hLx c.hLy he μ₀
  V := c.V
  rho := c.rho
  a := c.a
  eta := c.eta
  b := c.b
  sp := gaussianInitialDensity_smooth c.Lx c.Ly ε c.hLx c.hLy he μ₀
  pp := gaussianInitialDensity_positive c.Lx c.Ly ε c.hLx c.hLy he μ₀
  per_p := gaussianInitialDensity_periodic c.Lx c.Ly ε c.hLx c.hLy he μ₀
  sV := c.sV
  srho := c.srho
  sa := c.sa
  seta := c.seta
  sb := c.sb
  pV := c.pV
  pa := c.pa
  peta := c.peta
  per_V := c.per_V
  per_rho := c.per_rho
  per_a := c.per_a
  per_eta := c.per_eta
  per_b := c.per_b

theorem PeriodicLSVCoefficients.gaussianInitialData_mass (c : PeriodicLSVCoefficients)
    (ε : ℝ) (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    rectIntegral c.Lx c.Ly (fun x y => (c.gaussianInitialData ε he μ₀).p (x,y))=1 :=
  gaussianInitialDensity_mass c.Lx c.Ly ε c.hLx c.hLy he μ₀

theorem PeriodicLSVCoefficients.gaussianInitialData_marginal (c : PeriodicLSVCoefficients)
    (ε : ℝ) (he : 0 < ε) (μ₀ : ProbabilityMeasure (ℝ × ℝ)) :
    (c.gaussianInitialData ε he μ₀).q=gaussianInitialMarginal c.Lx ε μ₀ :=
  gaussianInitialDensity_marginal c.Lx c.Ly ε c.hLx c.hLy he μ₀

end
end LSV
