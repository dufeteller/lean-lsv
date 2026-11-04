import LSV.ScalarConstructedAllOrders
import LSV.ScalarConstructedTimeDerivative
import LSV.ScalarScoreTimeDerivative

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Commutation of weak derivatives on all smooth periodic tests vanishing
at the time endpoints. No classical differentiability of f is required. -/
theorem scalar_weak_time_space_commute (T L : ℝ) (f F D E : ℝ × ℝ → ℝ)
    (hx : HasScalarPeriodicWeakDerivative T L f F)
    (ht : HasScalarPeriodicWeakTimeDerivative T L f D)
    (hD : HasScalarPeriodicWeakDerivative T L D E) :
    HasScalarPeriodicWeakTimeDerivative T L F E := by
  refine ⟨hx.2.1,hD.2.1,?_⟩
  intro φ h0 hT
  have hx0 : ∀ x, scalarDerivativeTest L φ (0,x)=0 := by
    intro x
    have h := smooth_slice_derivative_y (φ : ℝ × ℝ → ℝ) φ.property.1 0 x
    have he : (fun y => φ (0,y))=fun _ => (0:ℝ) := funext h0
    rw [he] at h
    simpa only [deriv_const,scalarDerivativeTest,scalarPeriodicDerivative,partialY,
      LinearMap.coe_mk,AddHom.coe_mk,Subtype.coe_mk] using h.deriv.symm
  have hxT : ∀ x, scalarDerivativeTest L φ (T,x)=0 := by
    intro x
    have h := smooth_slice_derivative_y (φ : ℝ × ℝ → ℝ) φ.property.1 T x
    have he : (fun y => φ (T,y))=fun _ => (0:ℝ) := funext hT
    rw [he] at h
    simpa only [deriv_const,scalarDerivativeTest,scalarPeriodicDerivative,partialY,
      LinearMap.coe_mk,AddHom.coe_mk,Subtype.coe_mk] using h.deriv.symm
  let ψ : scalarPeriodicTests L := ⟨partialX (φ : ℝ × ℝ → ℝ),
    smooth_partialX _ φ.property.1,partialX_spatial_periodic _ φ.property.1 L φ.property.2⟩
  have h₁ := hD.2.2 φ
  have h₂ := ht.2.2 (scalarDerivativeTest L φ) hx0 hxT
  have h₃ := hx.2.2 ψ
  have he : partialX (scalarDerivativeTest L φ : ℝ × ℝ → ℝ)=
      scalarPeriodicDerivative L ψ := by
    funext tx
    exact smooth_mixed_partials_commute _ φ.property.1 tx
  rw [he] at h₂
  change (∫ tx, F tx*partialX (φ : ℝ × ℝ → ℝ) tx ∂activePriceMeasure T L)=_ at h₃
  change (∫ tx, D tx*scalarPeriodicDerivative L φ tx ∂activePriceMeasure T L)=_ at h₂
  linarith

/-- Spatial derivatives of the genuine scalar generator, written in weak
Leibniz form. The coefficient depends on time as well as space. -/
def scalarJetTimeRhs (a : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ)
    (k : ℕ) (tx : ℝ × ℝ) : ℝ :=
  (scalarProductJet a f (k+2) tx+scalarProductJet a f (k+1) tx)/2

theorem scalarJetTimeRhs_weak_derivative (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (f : ℕ → ℝ × ℝ → ℝ)
    (hd : ∀ k, HasScalarPeriodicWeakDerivative T L (f k) (f (k+1))) (k : ℕ) :
    HasScalarPeriodicWeakDerivative T L (scalarJetTimeRhs a f k) (scalarJetTimeRhs a f (k+1)) := by
  have h := scalar_periodic_weak_div_const T L _ _ 2
    (scalar_periodic_weak_add T L _ _ _ _
      (scalarProductJet_weak_derivative T L a ha hp f (k+2) (fun i _ => hd i))
      (scalarProductJet_weak_derivative T L a ha hp f (k+1) (fun i _ => hd i)))
  change HasScalarPeriodicWeakDerivative T L
    (fun tx => (scalarProductJet a f (k+2) tx+scalarProductJet a f (k+1) tx)/2)
    (fun tx => (scalarProductJet a f ((k+1)+2) tx+scalarProductJet a f ((k+1)+1) tx)/2)
  simpa only [Nat.add_assoc,Nat.reduceAdd] using h

theorem scalarJetTimeRhs_square (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (f : ℕ → ℝ × ℝ → ℝ)
    (hi : ∀ k, Integrable (f k) (activePriceMeasure T L))
    (hs : ∀ k, Integrable (fun tx => (f k tx)^2) (activePriceMeasure T L)) (k : ℕ) :
    Integrable (fun tx => (scalarJetTimeRhs a f k tx)^2) (activePriceMeasure T L) := by
  have h₁ := scalarProductJet_integrable T L a ha f (k+2) (fun i _ => hi i)
  have h₂ := scalarProductJet_integrable T L a ha f (k+1) (fun i _ => hi i)
  have h := integrable_square_add h₁.aestronglyMeasurable h₂.aestronglyMeasurable
    (scalarProductJet_square T L a ha f (k+2) (fun i _ => hi i) (fun i _ => hs i))
    (scalarProductJet_square T L a ha f (k+1) (fun i _ => hi i) (fun i _ => hs i))
  simpa only [scalarJetTimeRhs,div_pow,Pi.add_apply] using h.div_const ((2:ℝ)^2)

namespace SmoothPeriodicScalarInput

/-- The constructed spatial derivative of every order solves the spatially
differentiated scalar equation in time, with its actual L2 right hand side. -/
theorem spatialWeakDerivative_time_derivative (d : SmoothPeriodicScalarInput) (k : ℕ) :
    HasScalarPeriodicWeakTimeDerivative d.T d.L (d.spatialWeakDerivative k)
      (scalarJetTimeRhs d.a d.spatialWeakDerivative k) := by
  induction k with
  | zero =>
    have h := d.weakDensity_time_derivative (d.spatialWeakDerivative 1) (d.spatialWeakDerivative 2)
      (by simpa only [d.spatialWeakDerivative_zero] using d.spatialWeakDerivative_derivative 0)
      (d.spatialWeakDerivative_derivative 1)
    have he : scalarJetTimeRhs d.a d.spatialWeakDerivative 0=
        d.scalarParabolicRhs (d.spatialWeakDerivative 1) (d.spatialWeakDerivative 2) := by
      funext tx
      simp only [scalarJetTimeRhs,scalarProductJet,spatialWeakDerivative_zero,scalarParabolicRhs]
      ring
    simpa only [spatialWeakDerivative_zero,he] using h
  | succ k ih =>
    exact scalar_weak_time_space_commute d.T d.L _ _ _ _
      (d.spatialWeakDerivative_derivative k) ih
      (scalarJetTimeRhs_weak_derivative d.T d.L d.a d.smooth_a d.periodic_a
        d.spatialWeakDerivative d.spatialWeakDerivative_derivative k)

theorem spatialWeakDerivative_time_square (d : SmoothPeriodicScalarInput) (k : ℕ) :
    Integrable (fun tx => (scalarJetTimeRhs d.a d.spatialWeakDerivative k tx)^2)
      (activePriceMeasure d.T d.L) :=
  scalarJetTimeRhs_square d.T d.L d.a d.smooth_a d.spatialWeakDerivative
    d.spatialWeakDerivative_integrable d.spatialWeakDerivative_square k

/-- A single coherent family of all spatial weak derivatives, with their
weak time derivatives identified by the scalar equation. All belong to L2
on the fixed cylinder. Classical smoothness and positivity are not asserted. -/
theorem weakDensity_all_orders_parabolic (d : SmoothPeriodicScalarInput) :
    ∃ f : ℕ → ℝ × ℝ → ℝ,
      f 0=d.weakDensity ∧
      (∀ k, HasScalarPeriodicWeakDerivative d.T d.L (f k) (f (k+1))) ∧
      (∀ k, Integrable (fun tx => (f k tx)^2) (activePriceMeasure d.T d.L)) ∧
      (∀ k, HasScalarPeriodicWeakTimeDerivative d.T d.L (f k) (scalarJetTimeRhs d.a f k)) ∧
      (∀ k, Integrable (fun tx => (scalarJetTimeRhs d.a f k tx)^2) (activePriceMeasure d.T d.L)) :=
  ⟨d.spatialWeakDerivative,d.spatialWeakDerivative_zero,d.spatialWeakDerivative_derivative,
    d.spatialWeakDerivative_square,d.spatialWeakDerivative_time_derivative,
    d.spatialWeakDerivative_time_square⟩

end SmoothPeriodicScalarInput
end
end LSV
