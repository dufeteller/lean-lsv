import LSV.ScalarConstructedClassicalDensity

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial jets suffice to differentiate a compact time integral. No
derivative across either temporal endpoint is used. -/
theorem timeSliceIntegral_jet_derivative (l r : ℝ)
    (F : ℕ → ℝ × ℝ → ℝ) (hc : ∀ k, Continuous (F k))
    (hd : ∀ k t x, HasDerivAt (fun y => F k (t,y)) (F (k+1) (t,x)) x)
    (k : ℕ) (x : ℝ) :
    HasDerivAt (timeSliceIntegral l r (F k))
      (timeSliceIntegral l r (F (k+1)) x) x :=
  hasDerivAt_integral_Icc (fun x t => F k (t,x)) (fun x t => F (k+1) (t,x))
    l r x ((hc k).comp (continuous_snd.prodMk continuous_fst))
    ((hc (k+1)).comp (continuous_snd.prodMk continuous_fst)) (fun x t => hd k t x)

theorem timeSliceIntegral_jet_smooth (l r : ℝ)
    (F : ℕ → ℝ × ℝ → ℝ) (hc : ∀ k, Continuous (F k))
    (hd : ∀ k t x, HasDerivAt (fun y => F k (t,y)) (F (k+1) (t,x)) x)
    (k : ℕ) : ContDiff ℝ ∞ (timeSliceIntegral l r (F k)) := by
  have hall : ∀ n : ℕ, ∀ k, ContDiff ℝ n (timeSliceIntegral l r (F k)) := by
    intro n
    induction n with
    | zero =>
      intro j
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr
        (fun x => (timeSliceIntegral_jet_derivative l r F hc hd j x).continuousAt))
    | succ n ih =>
      intro j
      rw [show ((n+1 : ℕ) : ℕ∞ω)=(n : ℕ∞ω)+1 by simp,contDiff_succ_iff_deriv]
      refine ⟨fun x => (timeSliceIntegral_jet_derivative l r F hc hd j x).differentiableAt,
        by simp,?_⟩
      rw [funext (fun x => (timeSliceIntegral_jet_derivative l r F hc hd j x).deriv)]
      exact ih (j+1)
  exact contDiff_infty.mpr (fun n => hall n k)

namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput} (g : ClassicalPeriodicScalarDensity d)

theorem fluxJet_continuous (k : ℕ) : Continuous (scalarProductJet d.a g.jet k) :=
  scalarProductJet_continuous d.a d.smooth_a g.jet g.continuous k

theorem fluxJet_spatial (k : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => scalarProductJet d.a g.jet k (t,y))
      (scalarProductJet d.a g.jet (k+1) (t,x)) x :=
  scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial k t x

theorem averagedFlux_smooth (l r : ℝ) :
    ContDiff ℝ ∞ (timeSliceIntegral l r (fun w => d.a w*g.jet 0 w)) :=
  timeSliceIntegral_jet_smooth l r (scalarProductJet d.a g.jet)
    g.fluxJet_continuous g.fluxJet_spatial 0

theorem averagedPrice_smooth (l r : ℝ) (hlr : l<r) (hr : r∈Icc 0 d.T) :
    ContDiff ℝ ∞ (averagedPrice l r d.a (g.jet 0)) :=
  (g.averagedFlux_smooth l r).div
    (contDiff_const.mul (g.smooth_space 0 r))
    (fun x => mul_ne_zero (sub_pos.mpr hlr).ne' (g.positive r hr x).ne')

/-- FTC with the actual one-sided endpoint derivatives, not a smooth time
extension. It applies to every spatial jet of the same scalar density. -/
theorem jet_evolution (k : ℕ) (l r x : ℝ) (hlr : l<r)
    (hl : l∈Icc 0 d.T) (hr : r∈Icc 0 d.T) :
    (∫ t in Icc l r,
      (scalarProductJet d.a g.jet (k+2) (t,x)+scalarProductJet d.a g.jet (k+1) (t,x))/2)=
      g.jet k (r,x)-g.jet k (l,x) := by
  have hc := (g.continuous k).comp (continuous_id.prodMk (continuous_const (y := x)))
  have hF := (((g.fluxJet_continuous (k+2)).add (g.fluxJet_continuous (k+1))).div_const 2).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlr
    (fun t ht => (g.time_equation k t ⟨hl.1.trans ht.1.le,ht.2.le.trans hr.2⟩ x).hasDerivAt
      (Icc_mem_nhds (hl.1.trans_lt ht.1) (ht.2.trans_le hr.2)))
    (hF.intervalIntegrable l r)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rwa [intervalIntegral.integral_of_le hlr.le,← integral_Icc_eq_integral_Ioc] at he

/-- The scalar discrete equation of the nonlinear Fourier step follows
from the constructed PDE. No discrete closure is supplied as an assumption. -/
theorem averagedPrice_exact_step (l r : ℝ) (hlr : l<r)
    (hl : l∈Icc 0 d.T) (hr : r∈Icc 0 d.T) (x : ℝ) :
    (g.jet 0 (r,x)-g.jet 0 (l,x))/(r-l)=
      scalarForward (averagedPrice l r d.a (g.jet 0)) (fun x => g.jet 0 (r,x)) x := by
  let F := scalarProductJet d.a g.jet
  have hd (k : ℕ) (y : ℝ) :=
    (timeSliceIntegral_jet_derivative l r F g.fluxJet_continuous g.fluxJet_spatial k y).div_const (r-l)
  have he := averagedPrice_flux l r d.a (g.jet 0) (g.positive r hr)
  have hD : deriv (fun y => timeSliceIntegral l r (F 0) y/(r-l))=
      (fun y => timeSliceIntegral l r (F 1) y/(r-l)) := funext (fun y => (hd 0 y).deriv)
  unfold scalarForward
  simp_rw [show ∀ y, averagedPrice l r d.a (g.jet 0) y*g.jet 0 (r,y)=
    timeSliceIntegral l r (F 0) y/(r-l) from fun y => congrFun he y]
  rw [hD]
  have hDD := ((hd 1 x).add (hd 0 x) |>.div_const 2).deriv
  simp only [Pi.add_apply] at hDD
  rw [hDD]
  have hi1 : Integrable (fun t => scalarProductJet d.a g.jet 1 (t,x))
      (volume.restrict (Icc l r)) := ((g.fluxJet_continuous 1).comp (continuous_id.prodMk
    (continuous_const (y := x)))).integrableOn_Icc (a := l) (b := r)
  have hi2 : Integrable (fun t => scalarProductJet d.a g.jet 2 (t,x))
      (volume.restrict (Icc l r)) := ((g.fluxJet_continuous 2).comp (continuous_id.prodMk
    (continuous_const (y := x)))).integrableOn_Icc (a := l) (b := r)
  have hi := g.jet_evolution 0 l r x hlr hl hr
  simp only [Nat.zero_add,integral_div,integral_add hi2 hi1] at hi
  change (g.jet 0 (r,x)-g.jet 0 (l,x))/(r-l)=
    ((timeSliceIntegral l r (F 2) x/(r-l))+(timeSliceIntegral l r (F 1) x/(r-l)))/2
  rw [← hi]
  dsimp [timeSliceIntegral,F]
  ring

end ClassicalPeriodicScalarDensity
end
end LSV
