import LSV.ScalarJetEnergy

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ScalarWeakJet
variable {T L : ℝ} {q : ℝ × ℝ → ℝ} {n : ℕ}

/-- Extend a finite jet without changing any of its already known values. -/
def extend (j : ScalarWeakJet T L q n) (R : ℝ × ℝ → ℝ)
    (hR : HasScalarPeriodicWeakDerivative T L (j.value n) R)
    (hR2 : Integrable (fun tx => (R tx)^2) (activePriceMeasure T L)) :
    ScalarWeakJet T L q (n+1) where
  value k := if k=n+1 then R else j.value k
  zero := by simp [j.zero]
  integrable k hk := by
    split_ifs with he
    · exact hR.2.1
    · exact j.integrable k (by omega)
  square k hk := by
    split_ifs with he
    · exact hR2
    · exact j.square k (by omega)
  derivative k hk := by
    by_cases he : k=n
    · subst k
      simpa using hR
    · have hkn : k<n := by omega
      have h₁ : k≠n+1 := by omega
      have h₂ : k+1≠n+1 := by omega
      simpa only [h₁,h₂,ite_false] using j.derivative k hkn

theorem extend_value_le (j : ScalarWeakJet T L q n) (R : ℝ × ℝ → ℝ)
    (hR : HasScalarPeriodicWeakDerivative T L (j.value n) R)
    (hR2 : Integrable (fun tx => (R tx)^2) (activePriceMeasure T L))
    (k : ℕ) (hk : k≤n) : (j.extend R hR hR2).value k=j.value k := by
  have h : k≠n+1 := by omega
  simp only [extend,h,ite_false]

end ScalarWeakJet

namespace SmoothPeriodicScalarInput

/-- Passing the next energy bound to the quadratic dual constructs the next
weak derivative. The only density data here are the already known finite jet. -/
theorem jet_next_weak_derivative (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) :
    ∃ R : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative d.T d.L (j.value n) R ∧
      Integrable (fun tx => (R tx)^2) (activePriceMeasure d.T d.L) := by
  obtain ⟨C,_,hb⟩ := d.compact_jet_next_energy n j
  apply scalar_weak_derivative_of_square_dual d.T d.L (j.value n) (j.integrable n le_rfl)
  refine ⟨C,?_⟩
  rintro _ ⟨φ,rfl⟩
  have he := d.compact_jet_test_tendsto n j.value j.zero j.derivative (scalarDerivativeTest d.L φ)
  have he' := (he.const_mul (-2)).sub_const (∫ tx, (φ tx)^2 ∂d.scalarOccupationBase)
  have hle := le_of_tendsto he' (Eventually.of_forall (fun m =>
    (d.smoothed_gradient_dual_le
      ((scalarCompactKernel d.L (scalarSmoothingRadius d.L m) d.hL
        (scalarSmoothingRadius_pos d.hL m)).iterDerivative n) φ).trans
      (hb _ (scalarSmoothingRadius_pos d.hL m) (scalarSmoothingRadius_small d.hL m))))
  rwa [d.scalarOccupationBase_eq_active] at hle

def extendWeakJet (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) : ScalarWeakJet d.T d.L d.weakDensity (n+1) :=
  j.extend (d.jet_next_weak_derivative n j).choose
    (d.jet_next_weak_derivative n j).choose_spec.1
    (d.jet_next_weak_derivative n j).choose_spec.2

theorem extendWeakJet_value_le (d : SmoothPeriodicScalarInput) (n : ℕ)
    (j : ScalarWeakJet d.T d.L d.weakDensity n) (k : ℕ) (hk : k≤n) :
    (d.extendWeakJet n j).value k=j.value k :=
  j.extend_value_le _ _ _ k hk

/-- The induction starts with the actual density and its established L2
estimate. No candidate classical density is supplied. -/
def initialWeakJet (d : SmoothPeriodicScalarInput) : ScalarWeakJet d.T d.L d.weakDensity 0 where
  value _ := d.weakDensity
  zero := rfl
  integrable _ _ := d.weakDensity_active_integrable
  square _ _ := (d.weakDensity_H1_regular.choose_spec).2.1
  derivative k hk := by omega

/-- Coherent finite jets, obtained by repeated energy estimates. -/
def spatialJet (d : SmoothPeriodicScalarInput) : (n : ℕ) → ScalarWeakJet d.T d.L d.weakDensity n
  | 0 => d.initialWeakJet
  | n+1 => d.extendWeakJet n (d.spatialJet n)

def spatialWeakDerivative (d : SmoothPeriodicScalarInput) (k : ℕ) : ℝ × ℝ → ℝ :=
  (d.spatialJet k).value k

theorem spatialWeakDerivative_zero (d : SmoothPeriodicScalarInput) :
    d.spatialWeakDerivative 0=d.weakDensity := rfl

theorem spatialWeakDerivative_integrable (d : SmoothPeriodicScalarInput) (k : ℕ) :
    Integrable (d.spatialWeakDerivative k) (activePriceMeasure d.T d.L) :=
  (d.spatialJet k).integrable k le_rfl

theorem spatialWeakDerivative_square (d : SmoothPeriodicScalarInput) (k : ℕ) :
    Integrable (fun tx => (d.spatialWeakDerivative k tx)^2) (activePriceMeasure d.T d.L) :=
  (d.spatialJet k).square k le_rfl

theorem spatialWeakDerivative_derivative (d : SmoothPeriodicScalarInput) (k : ℕ) :
    HasScalarPeriodicWeakDerivative d.T d.L (d.spatialWeakDerivative k)
      (d.spatialWeakDerivative (k+1)) := by
  have h := (d.spatialJet (k+1)).derivative k (by omega)
  have he : (d.spatialJet (k+1)).value k=(d.spatialJet k).value k :=
    d.extendWeakJet_value_le k (d.spatialJet k) k le_rfl
  rw [he] at h
  exact h

/-- All spatial weak derivatives in L2 for ONE constructed scalar density.
The derivative sequence is coherent: f_(k+1) is the weak derivative of f_k.
This is fixed-torus Sobolev regularity, not yet a classical representative,
strict positivity, or estimates uniform over expanding tori. -/
theorem weakDensity_all_spatial_orders (d : SmoothPeriodicScalarInput) :
    ∃ f : ℕ → ℝ × ℝ → ℝ,
      f 0=d.weakDensity ∧
      (∀ k, HasScalarPeriodicWeakDerivative d.T d.L (f k) (f (k+1))) ∧
      (∀ k, Integrable (fun tx => (f k tx)^2) (activePriceMeasure d.T d.L)) :=
  ⟨d.spatialWeakDerivative,d.spatialWeakDerivative_zero,
    d.spatialWeakDerivative_derivative,d.spatialWeakDerivative_square⟩

end SmoothPeriodicScalarInput
end
end LSV
