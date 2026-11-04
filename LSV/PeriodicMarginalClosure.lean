import LSV.PeriodicEntropyLowerBound

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- The scalar forward operator in divergence form. -/
def scalarForward (a q : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun t => (deriv (fun s => a s*q s) t+a t*q t)/2) x

namespace TorusLSVData

theorem smooth_operator (d : TorusLSVData) : ContDiff ℝ ∞ d.operator :=
  ((smooth_partialX _ d.smooth_X).add (smooth_partialY _ d.smooth_Y)).add
    (smooth_partialX _ d.smooth_C)

theorem price_flux_marginal (d : TorusLSVData) :
    marginal d.Ly d.P = fun x => d.a x*d.q x := by
  funext x
  change (∫ y in Icc 0 d.Ly, (d.a x*d.w (x,y))*d.p (x,y)) = d.a x*d.q x
  rw [show (fun y => (d.a x*d.w (x,y))*d.p (x,y)) =
      (fun y => d.a x*(d.w (x,y)*d.p (x,y))) by funext y; ring,
    integral_const_mul,d.calibration_mass]

theorem price_divergence_marginal (d : TorusLSVData) :
    marginal d.Ly d.X = fun x => (deriv (fun s => d.a s*d.q s) x+d.a x*d.q x)/2 := by
  funext x
  change (∫ y in Icc 0 d.Ly, (partialX d.P (x,y)+d.P (x,y))/2) = _
  rw [integral_div,integral_add
    (d.slice_integrable (smooth_partialX _ d.smooth_P).continuous x)
    (d.slice_integrable d.smooth_P.continuous x)]
  have hd := (marginal_derivative d.Ly d.P d.smooth_P x).deriv
  change deriv (marginal d.Ly d.P) x=(∫ y in Icc 0 d.Ly, partialX d.P (x,y)) at hd
  rw [← hd]
  change (deriv (marginal d.Ly d.P) x+marginal d.Ly d.P x)/2 = _
  rw [d.price_flux_marginal]

theorem factor_divergence_marginal_zero (d : TorusLSVData) (x : ℝ) :
    marginal d.Ly (partialY d.Y) x=0 := by
  have hi := integral_periodic_derivative (fun y => d.Y (x,y)) (fun y => partialY d.Y (x,y))
    d.Ly 0 (d.per_Y.2 x) (smooth_slice_derivative_y _ d.smooth_Y x)
    ((smooth_partialY _ d.smooth_Y).continuous.comp (continuous_const.prodMk continuous_id))
  simpa only [marginal,zero_add,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le d.hLy.le] using hi

/-- The ACTUAL nonlinear joint operator has the closed scalar marginal.
The mixed and factor derivatives cancel by periodicity; the price closure
is derived from exact calibration and differentiation under the integral. -/
theorem operator_marginal (d : TorusLSVData) (x : ℝ) :
    marginal d.Ly d.operator x=scalarForward d.a d.q x := by
  have hXi := d.slice_integrable (smooth_partialX _ d.smooth_X).continuous x
  have hYi := d.slice_integrable (smooth_partialY _ d.smooth_Y).continuous x
  have hCi := d.slice_integrable (smooth_partialX _ d.smooth_C).continuous x
  change (∫ y in Icc 0 d.Ly, (partialX d.X (x,y)+partialY d.Y (x,y))+partialX d.C (x,y)) = _
  have hXY : Integrable (fun y => partialX d.X (x,y)+partialY d.Y (x,y)) (volume.restrict (Icc 0 d.Ly)) := hXi.add hYi
  rw [integral_add hXY hCi,integral_add hXi hYi]
  have hdx := (marginal_derivative d.Ly d.X d.smooth_X x).deriv
  have hdc := (marginal_derivative d.Ly d.C d.smooth_C x).deriv
  change deriv (marginal d.Ly d.X) x=(∫ y in Icc 0 d.Ly, partialX d.X (x,y)) at hdx
  change deriv (marginal d.Ly d.C) x=(∫ y in Icc 0 d.Ly, partialX d.C (x,y)) at hdc
  rw [← hdx,← hdc]
  have hCzero : marginal d.Ly d.C = fun _ => 0 := funext d.mixed_mass_zero
  change deriv (marginal d.Ly d.X) x+marginal d.Ly (partialY d.Y) x+deriv (marginal d.Ly d.C) x = _
  rw [d.price_divergence_marginal,d.factor_divergence_marginal_zero,hCzero]
  simp only [deriv_const,add_zero,scalarForward]

def stepResidual (d : TorusLSVData) (pOld : ℝ × ℝ → ℝ) (τ : ℝ) (w : ℝ × ℝ) : ℝ :=
  (d.p w-pOld w)/τ-d.operator w

theorem stepResidual_marginal (d : TorusLSVData) (pOld : ℝ × ℝ → ℝ)
    (hpOld : Continuous pOld) (τ : ℝ) (x : ℝ) :
    marginal d.Ly (d.stepResidual pOld τ) x =
      (d.q x-marginal d.Ly pOld x)/τ-scalarForward d.a d.q x := by
  have hiOld : Integrable (fun y => pOld (x,y)) (volume.restrict (Icc 0 d.Ly)) :=
    (hpOld.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc
  have hiP := d.slice_integrable d.sp.continuous x
  have hiO := d.slice_integrable d.smooth_operator.continuous x
  change (∫ y in Icc 0 d.Ly, (d.p (x,y)-pOld (x,y))/τ-d.operator (x,y)) = _
  have hdiff : Integrable (fun y => (d.p (x,y)-pOld (x,y))/τ) (volume.restrict (Icc 0 d.Ly)) := (hiP.sub hiOld).div_const τ
  rw [integral_sub hdiff hiO,integral_div,integral_sub hiP hiOld]
  change (d.q x-marginal d.Ly pOld x)/τ-marginal d.Ly d.operator x = _
  rw [d.operator_marginal]

/-- The residual annihilates every x-only field because its marginal is
DERIVED to vanish from the scalar implicit step, not postulated. -/
theorem stepResidual_annihilates_scalar (d : TorusLSVData) (pOld : ℝ × ℝ → ℝ)
    (hpOld : Continuous pOld) (τ : ℝ)
    (hscalar : ∀ x, (d.q x-marginal d.Ly pOld x)/τ=scalarForward d.a d.q x)
    (c : ℝ → ℝ) :
    rectIntegral d.Lx d.Ly (fun x y => d.stepResidual pOld τ (x,y)*c x)=0 := by
  unfold rectIntegral
  have he : (fun x => ∫ y in Icc 0 d.Ly, d.stepResidual pOld τ (x,y)*c x) = fun _ => 0 := by
    funext x
    rw [integral_mul_const]
    change marginal d.Ly (d.stepResidual pOld τ) x*c x=0
    rw [d.stepResidual_marginal pOld hpOld τ x,hscalar x,sub_self,zero_mul]
  rw [he]
  simp
end TorusLSVData
end
end LSV
