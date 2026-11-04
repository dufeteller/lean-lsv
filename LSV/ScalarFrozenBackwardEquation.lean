import LSV.ScalarGaussianVarianceDerivative
import LSV.ScalarFrozenVarianceTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The actual error kernel for the backward operator, frozen at the
terminal point y. Neither a time derivative nor a second spatial derivative
of the coefficient is part of its definition. -/
def scalarTerminalDefect (a : ℝ × ℝ → ℝ) (s t x y : ℝ) : ℝ :=
  let A := scalarFrozenVariance a s t y
  (a (s,x)-a (s,y))/2 *
    (scalarGaussianSecond (y+A/2) A x-scalarGaussianFirst (y+A/2) A x)

/-- Time differentiation of the explicitly frozen Gaussian. The derivative
of the integrated variance is supplied by the proved Lebesgue FTC below. -/
theorem scalarTerminalFrozenGaussian_hasDerivAt_time
    (a : ℝ × ℝ → ℝ) (s t x y : ℝ) (hA : 0<scalarFrozenVariance a s t y)
    (hAd : HasDerivAt (fun u => scalarFrozenVariance a u t y) (-a (s,y)) s) :
    HasDerivAt (fun u => scalarTerminalFrozenGaussian a u t x y)
      (-a (s,y)/2 *
        (scalarGaussianSecond (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x-
         scalarGaussianFirst (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x)) s := by
  have hd := (scalarBackwardGaussian_hasDerivAt_variance (scalarFrozenVariance a s t y) x y hA).comp s hAd
  have hp : ∀ᶠ u in 𝓝 s,0<scalarFrozenVariance a u t y :=
    hAd.continuousAt.eventually (Ioi_mem_nhds hA)
  have he : (fun u => scalarTerminalFrozenGaussian a u t x y)=ᶠ[𝓝 s]
      (fun u => scalarBackwardGaussian (scalarFrozenVariance a u t y) x y) := by
    filter_upwards [hp] with u hu
    exact (scalarBackwardGaussian_eq_pdf _ x y hu.le).symm
  convert hd.congr_of_eventuallyEq he using 1
  rw [scalarBackwardGaussian_variance_generator _ x y hA]
  ring

/-- Exact backward equation with its true coefficient defect, for a.e.
starting time and all starting positions. Time remains merely Borel. -/
theorem scalarTerminalFrozenGaussian_backward_equation_ae
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r t y lo hi : ℝ)
    (hrt : r<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi) :
    ∀ᵐ s ∂volume.restrict (Ioo r t),∀ x : ℝ,
      deriv (fun u => scalarTerminalFrozenGaussian a u t x y) s+
        a (s,x)/2 *
          (deriv (deriv (fun z => scalarTerminalFrozenGaussian a s t z y)) x-
           deriv (fun z => scalarTerminalFrozenGaussian a s t z y) x)=
        scalarTerminalDefect a s t x y := by
  have hd := scalarFrozenVariance_left_hasDerivAt_ae a ha r t y lo hi hrt.le hb
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hd,
    ae_restrict_mem measurableSet_Ioo] with s hs hst
  intro x
  have hA : 0<scalarFrozenVariance a s t y :=
    scalarFrozenVariance_pos a ha s t y lo hi hst.2 hlo
      (fun u hu => hb u ⟨hst.1.le.trans hu.1,hu.2⟩)
  rw [(scalarTerminalFrozenGaussian_hasDerivAt_time a s t x y hA hs).deriv,
    scalarTerminalFrozenGaussian_deriv_two_source a s t y hA,
    (scalarTerminalFrozenGaussian_hasDerivAt_source a s t x y hA).deriv]
  dsimp only [scalarTerminalDefect]
  ring

/-- Lipschitz continuity of a supplies exactly the distance factor which
reduces the Gaussian second-derivative singularity by one half power. -/
theorem scalarTerminalDefect_lipschitz_bound
    (a : ℝ × ℝ → ℝ) (s t x y : ℝ) (K : ℝ≥0)
    (hK : LipschitzWith K (fun z => a (s,z))) :
    |scalarTerminalDefect a s t x y|≤
      (K:ℝ)/2 * |x-y| *
        (|scalarGaussianSecond (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x|+
         |scalarGaussianFirst (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x|) := by
  have hc : |a (s,x)-a (s,y)|≤(K:ℝ)*|x-y| := by
    simpa only [Real.dist_eq] using hK.dist_le_mul x y
  dsimp only [scalarTerminalDefect]
  rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ ((K:ℝ)*|x-y|/2)*
        (|scalarGaussianSecond (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x|+
         |scalarGaussianFirst (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x|) := by
      apply mul_le_mul (div_le_div_of_nonneg_right hc (by norm_num))
        (by simpa only [Real.norm_eq_abs] using (norm_sub_le
          (scalarGaussianSecond (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x)
          (scalarGaussianFirst (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x)))
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

end
end LSV
