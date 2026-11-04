import LSV.ScalarResolventWeakGradient

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- L2 control of combinations of the two fields constructed from the
same pair of laws. The coefficients are fixed real scalars. -/
theorem scalarResolventEnergy_linear_combination (μ ν : ProbabilityMeasure ℝ) (c d : ℝ) :
    Integrable (fun x => (c * (scalarResolventPotential μ x - scalarResolventPotential ν x) +
      d * (scalarResolventFeaturePotential μ x - scalarResolventFeaturePotential ν x))^2) ∧
      (∫ x, (c * (scalarResolventPotential μ x - scalarResolventPotential ν x) +
        d * (scalarResolventFeaturePotential μ x - scalarResolventFeaturePotential ν x))^2) ≤
          2*(c^2+d^2)*scalarResolventEnergy μ ν := by
  let u := fun x => scalarResolventPotential μ x - scalarResolventPotential ν x
  let g := fun x => scalarResolventFeaturePotential μ x - scalarResolventFeaturePotential ν x
  have hu2 : MemLp u 2 volume :=
    (scalarResolventPotential_memLp_two μ).sub (scalarResolventPotential_memLp_two ν)
  have hg2 : MemLp g 2 volume :=
    (scalarResolventFeaturePotential_memLp_two μ).sub (scalarResolventFeaturePotential_memLp_two ν)
  have hfg : MemLp (fun x => c*u x+d*g x) 2 volume :=
    (hu2.const_mul c).add (hg2.const_mul d)
  have hi : Integrable (fun x => (c*u x+d*g x)^2) :=
    (memLp_two_iff_integrable_sq hfg.aestronglyMeasurable).mp hfg
  have hui : Integrable (fun x => u x^2) := (scalarResolventEnergy_controls_potential μ ν).1
  have hgi : Integrable (fun x => g x^2) := (scalarResolventEnergy_square μ ν).1
  have hrhs : Integrable (fun x => (2*c^2)*u x^2+(2*d^2)*g x^2) :=
    (hui.const_mul _).add (hgi.const_mul _)
  have hb := integral_mono hi hrhs (fun x => show
      (c*u x+d*g x)^2 ≤ (2*c^2)*u x^2+(2*d^2)*g x^2 from by
        nlinarith [sq_nonneg (c*u x-d*g x)])
  rw [integral_add (hui.const_mul _) (hgi.const_mul _), integral_const_mul,
    integral_const_mul] at hb
  have hu : (∫ x, u x^2) ≤ scalarResolventEnergy μ ν :=
    (scalarResolventEnergy_controls_potential μ ν).2
  have hg : (∫ x, g x^2) = scalarResolventEnergy μ ν :=
    (scalarResolventEnergy_square μ ν).2.symm
  rw [hg] at hb
  refine ⟨hi, ?_⟩
  exact hb.trans (by nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hu)])

/-- The weak gradients, not independently prescribed fields, are controlled
by the same energy. The numerical constant is not claimed to be optimal. -/
theorem scalarResolventEnergy_controls_gradient (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun x => (scalarResolventPotentialGradient μ x -
      scalarResolventPotentialGradient ν x)^2) ∧
      (∫ x, (scalarResolventPotentialGradient μ x - scalarResolventPotentialGradient ν x)^2) ≤
        4*scalarResolventEnergy μ ν := by
  have hh := scalarResolventEnergy_linear_combination μ ν (-1) 1
  have he (x : ℝ) :
      (-1)*(scalarResolventPotential μ x-scalarResolventPotential ν x) +
        1*(scalarResolventFeaturePotential μ x-scalarResolventFeaturePotential ν x) =
      scalarResolventPotentialGradient μ x-scalarResolventPotentialGradient ν x := by
    dsimp [scalarResolventPotentialGradient]
    ring
  simp_rw [he] at hh
  norm_num at hh
  exact hh

/-- u-u' is the field paired with the diffusion flux in the scalar
resolvent energy calculation. -/
def scalarResolventTransportPotential (μ : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  scalarResolventPotential μ x - scalarResolventPotentialGradient μ x

theorem scalarResolventTransportPotential_memLp_two (μ : ProbabilityMeasure ℝ) :
    MemLp (scalarResolventTransportPotential μ) 2 volume :=
  (scalarResolventPotential_memLp_two μ).sub (scalarResolventPotentialGradient_memLp_two μ)

theorem scalarResolventEnergy_controls_transport (μ ν : ProbabilityMeasure ℝ) :
    Integrable (fun x => (scalarResolventTransportPotential μ x -
      scalarResolventTransportPotential ν x)^2) ∧
      (∫ x, (scalarResolventTransportPotential μ x - scalarResolventTransportPotential ν x)^2) ≤
        10*scalarResolventEnergy μ ν := by
  have hh := scalarResolventEnergy_linear_combination μ ν 2 (-1)
  have he (x : ℝ) :
      2*(scalarResolventPotential μ x-scalarResolventPotential ν x) +
        (-1)*(scalarResolventFeaturePotential μ x-scalarResolventFeaturePotential ν x) =
      scalarResolventTransportPotential μ x-scalarResolventTransportPotential ν x := by
    dsimp [scalarResolventTransportPotential, scalarResolventPotentialGradient]
    ring
  simp_rw [he] at hh
  norm_num at hh
  exact hh

/-- The quadratic generator FORM has the bound needed for Gronwall.
This is a spatial estimate only: identifying it with the time derivative
of the energy still requires the weak PDE evolution argument. When used
there, w must be identified as the difference of the two densities. -/
theorem scalarResolvent_generator_form_bound (μ ν : ProbabilityMeasure ℝ)
    (w a : ℝ → ℝ) (hw : MemLp w 2 volume) (ha : Measurable a)
    (amin amax : ℝ) (hmin : 0 ≤ amin)
    (hb : ∀ x, amin ≤ a x ∧ a x ≤ amax) :
    Integrable (fun x => a x*w x*(scalarResolventTransportPotential μ x -
      scalarResolventTransportPotential ν x-w x)) ∧
      (∫ x, a x*w x*(scalarResolventTransportPotential μ x -
        scalarResolventTransportPotential ν x-w x)) +
        amin/2*(∫ x, w x^2) ≤ 5*amax*scalarResolventEnergy μ ν := by
  let v := fun x => scalarResolventTransportPotential μ x - scalarResolventTransportPotential ν x
  have hv : MemLp v 2 volume :=
    (scalarResolventTransportPotential_memLp_two μ).sub
      (scalarResolventTransportPotential_memLp_two ν)
  have haw : MemLp (fun x => a x*w x) 2 volume := by
    apply hw.of_le_mul (ha.aestronglyMeasurable.mul hw.aestronglyMeasurable) (c := amax)
    exact ae_of_all _ (fun x => by
      change ‖a x*w x‖ ≤ amax*‖w x‖
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hmin.trans (hb x).1)]
      exact mul_le_mul_of_nonneg_right (hb x).2 (norm_nonneg _))
  have hi : Integrable (fun x => a x*w x*(v x-w x)) := haw.integrable_mul (hv.sub hw)
  have hwi : Integrable (fun x => w x^2) :=
    (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mp hw
  have hvi : Integrable (fun x => v x^2) := (scalarResolventEnergy_controls_transport μ ν).1
  have hbound := integral_mono hi ((hvi.const_mul (amax/2)).sub (hwi.const_mul (amin/2)))
    (fun x => show a x*w x*(v x-w x) ≤ amax/2*v x^2-amin/2*w x^2 from by
      have h0 := mul_nonneg (hmin.trans (hb x).1) (sq_nonneg (w x-v x))
      have h1 := mul_nonneg (sub_nonneg.mpr (hb x).1) (sq_nonneg (w x))
      have h2 := mul_nonneg (sub_nonneg.mpr (hb x).2) (sq_nonneg (v x))
      nlinarith)
  change (∫ x, a x*w x*(v x-w x)) ≤ ∫ x, amax/2*v x^2-amin/2*w x^2 at hbound
  rw [integral_sub (hvi.const_mul _) (hwi.const_mul _), integral_const_mul,
    integral_const_mul] at hbound
  have hvbound : (∫ x, v x^2) ≤ 10*scalarResolventEnergy μ ν :=
    (scalarResolventEnergy_controls_transport μ ν).2
  have hmax : 0 ≤ amax := hmin.trans ((hb 0).1.trans (hb 0).2)
  refine ⟨hi, ?_⟩
  nlinarith [mul_nonneg hmax (sub_nonneg.mpr hvbound)]

end
end LSV
