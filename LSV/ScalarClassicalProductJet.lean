import LSV.ScalarPeriodicJetExtension

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarProductJet_continuous (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (f : ℕ → ℝ × ℝ → ℝ) (hf : ∀ k, Continuous (f k)) (n : ℕ) :
    Continuous (scalarProductJet a f n) := by
  induction n generalizing a f with
  | zero => exact ha.continuous.mul (hf 0)
  | succ n ih =>
    exact (ih _ (smooth_partialY a ha) f hf).add
      (ih a ha (fun k => f (k+1)) (fun k => hf (k+1)))

theorem scalarProductJet_periodic (L : ℝ) (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (f : ℕ → ℝ × ℝ → ℝ) (hf : ∀ k t, Function.Periodic (fun x => f k (t,x)) L)
    (n : ℕ) (t : ℝ) : Function.Periodic (fun x => scalarProductJet a f n (t,x)) L := by
  induction n generalizing a f with
  | zero => exact (hp t).mul (hf 0 t)
  | succ n ih =>
    exact (ih _ (smooth_partialY a ha) (partialY_spatial_periodic a ha L hp) f hf).add
      (ih a ha hp (fun k => f (k+1)) (fun k => hf (k+1)))

theorem scalarProductJet_hasDerivAt (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (f : ℕ → ℝ × ℝ → ℝ)
    (hf : ∀ k t x, HasDerivAt (fun y => f k (t,y)) (f (k+1) (t,x)) x)
    (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => scalarProductJet a f n (t,y)) (scalarProductJet a f (n+1) (t,x)) x := by
  induction n generalizing a f with
  | zero =>
    convert (smooth_slice_derivative_y a ha t x).mul (hf 0 t x) using 1
    · rfl
    · rfl
  | succ n ih =>
    exact (ih _ (smooth_partialY a ha) f hf).add
      (ih a ha (fun k => f (k+1)) (fun k => hf (k+1)))

theorem scalarProductJet_kernel (L : ℝ) (a : ℝ × ℝ → ℝ) (ha : ContDiff ℝ ∞ a)
    (f : ℕ → ℝ × ℝ → ℝ)
    (hf : ∀ k t x, HasDerivAt (fun y => f k (t,y)) (f (k+1) (t,x)) x)
    (P : ScalarPeriodicKernel L) (t : ℝ) (hP : P.value=(fun x => a (t,x)*f 0 (t,x))) (n : ℕ) :
    (P.iterDerivative n).value=(fun x => scalarProductJet a f n (t,x)) := by
  induction n with
  | zero => exact hP
  | succ n ih =>
    change deriv (P.iterDerivative n).value=_
    rw [ih]
    exact funext (fun x => (scalarProductJet_hasDerivAt a ha f hf n t x).deriv)

end
end LSV
