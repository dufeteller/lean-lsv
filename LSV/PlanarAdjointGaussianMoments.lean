import LSV.PlanarGaussianKernelDensity
import LSV.PlanarGaussianRawMoments

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The six monomials needed when Taylor-expanding the source coordinate
of the actual adjoint Gaussian density. -/
def planarAdjointMomentMonomial : Fin 6 → (ℝ × ℝ) → ℝ :=
  ![fun _ => 1, Prod.fst, Prod.snd, fun z => z.1 ^ 2,
    fun z => z.1 * z.2, fun z => z.2 ^ 2]

def planarAdjointMomentValues (mx my a b c : ℝ) : Fin 6 → ℝ :=
  ![1, mx, my, a ^ 2 + mx ^ 2, a * b + mx * my, b ^ 2 + c ^ 2 + my ^ 2]

private def constantGaussianStep (mx my a b c : ℝ) : PlanarGaussianStep where
  meanX := fun _ => mx
  meanY := fun _ => my
  lowerXX := fun _ => a
  lowerYX := fun _ => b
  lowerYY := fun _ => c
  meanX_measurable := measurable_const
  meanY_measurable := measurable_const
  lowerXX_measurable := measurable_const
  lowerYX_measurable := measurable_const
  lowerYY_measurable := measurable_const

namespace PlanarGaussianStep

/-- Weighted Lebesgue integrability follows from the actual Gaussian
transition law, rather than being a premise on the explicit density. -/
theorem density_mul_integrable_iff (d : PlanarGaussianStep) (x : ℝ × ℝ)
    (ha : d.lowerXX x ≠ 0) (hc : d.lowerYY x ≠ 0) (f : (ℝ × ℝ) → ℝ) :
    Integrable (fun z => d.density x z * f z) volume ↔ Integrable f (d.kernel x) := by
  rw [d.kernel_eq_withDensity x ha hc,
    integrable_withDensity_iff_integrable_smul' (d.density_measurable x).ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (d.density_nonnegative x _), smul_eq_mul]

end PlanarGaussianStep

/-- All moments through order two of the *explicit* triangular density,
with their Lebesgue integrability. In particular the off-diagonal moment
uses the actual common Gaussian innovation. -/
theorem planarTriangularGaussianDensity_moments (mx my a b c : ℝ)
    (ha : a ≠ 0) (hc : c ≠ 0) (i : Fin 6) :
    Integrable (fun z => planarTriangularGaussianDensity mx my a b c z *
      planarAdjointMomentMonomial i z) volume ∧
    (∫ z, planarTriangularGaussianDensity mx my a b c z *
      planarAdjointMomentMonomial i z) = planarAdjointMomentValues mx my a b c i := by
  let d := constantGaussianStep mx my a b c
  have hinc := d.kernel_increment_integrable (0,0)
  have hquad := d.kernel_increment_quadratic_integrable (0,0)
  have hm := d.kernel_mean_increments (0,0)
  have hq := d.kernel_raw_second_moments (0,0)
  have hi : ∀ i : Fin 6, Integrable (planarAdjointMomentMonomial i) (d.kernel (0,0)) := by
    intro i
    fin_cases i
    · exact integrable_const 1
    · simpa [planarAdjointMomentMonomial] using hinc.1
    · simpa [planarAdjointMomentMonomial] using hinc.2
    · simpa [planarAdjointMomentMonomial] using hquad.1
    · simpa [planarAdjointMomentMonomial] using hquad.2.1
    · simpa [planarAdjointMomentMonomial] using hquad.2.2
  have he : ∀ i : Fin 6, (∫ z, planarAdjointMomentMonomial i z ∂d.kernel (0,0)) =
      planarAdjointMomentValues mx my a b c i := by
    intro i
    fin_cases i
    · simp [planarAdjointMomentMonomial, planarAdjointMomentValues]
    · simpa [d, constantGaussianStep, planarAdjointMomentMonomial,
        planarAdjointMomentValues] using hm.1
    · simpa [d, constantGaussianStep, planarAdjointMomentMonomial,
        planarAdjointMomentValues] using hm.2
    · simpa [d, constantGaussianStep, planarAdjointMomentMonomial,
        planarAdjointMomentValues] using hq.1
    · simpa [d, constantGaussianStep, planarAdjointMomentMonomial,
        planarAdjointMomentValues] using hq.2.1
    · simpa [d, constantGaussianStep, planarAdjointMomentMonomial,
        planarAdjointMomentValues] using hq.2.2
  refine ⟨(d.density_mul_integrable_iff (0,0) ha hc _).mpr (hi i), ?_⟩
  exact (d.kernel_integral_density (0,0) ha hc _).symm.trans (he i)

/-- The integrand after the exact adjoint rescaling: the density is
weighted at the *source* coordinate. No derivative of a time coefficient
is part of this definition. -/
def planarAdjointGaussianSource (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (x z : ℝ × ℝ) : ℝ :=
  ρ x * planarTriangularGaussianDensity (mx x) (my x) (a x) (b x) (c x) z

/-- Its six moments are exact, also for signed source weights. -/
theorem planarAdjointGaussianSource_moments (ρ mx my a b c : (ℝ × ℝ) → ℝ)
    (x : ℝ × ℝ) (ha : a x ≠ 0) (hc : c x ≠ 0) (i : Fin 6) :
    Integrable (fun z => planarAdjointGaussianSource ρ mx my a b c x z *
      planarAdjointMomentMonomial i z) volume ∧
    (∫ z, planarAdjointGaussianSource ρ mx my a b c x z *
      planarAdjointMomentMonomial i z) =
      ρ x * planarAdjointMomentValues (mx x) (my x) (a x) (b x) (c x) i := by
  have h := planarTriangularGaussianDensity_moments (mx x) (my x) (a x) (b x) (c x) ha hc i
  constructor
  · simpa only [planarAdjointGaussianSource, mul_assoc] using h.1.const_mul (ρ x)
  · simp only [planarAdjointGaussianSource, mul_assoc, integral_const_mul, h.2]

end
end LSV
