import LSV.ScalarLipschitzRepresentative

open MeasureTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ScalarLipschitzRepresentative

/-- The time-null modification retains both original weak spatial
derivatives on the same almost-everywhere time sections. In particular
neither derivative is reconstructed or strengthened pointwise in time. -/
theorem weak_derivative_sections
    {a : ℝ × ℝ→ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (r : ScalarLipschitzRepresentative a T lo hi K)
    (D DD : ℝ × ℝ→ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x=>a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x=>r.coefficient (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)) := by
  filter_upwards [r.equal_ae,hsec] with t ht hsecT
  have he : (fun x=>r.coefficient (t,x))=(fun x=>a (t,x)):=funext ht
  simpa only [he] using hsecT

/-- Spatial continuity at every time follows from the constructed
Lipschitz representative and is therefore not a new H1 assumption. -/
theorem continuous_spatial
    {a : ℝ × ℝ→ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (r : ScalarLipschitzRepresentative a T lo hi K) (t : ℝ) :
    Continuous (fun x=>r.coefficient (t,x)) :=
  (r.lipschitz t).continuous

/-- The section hypotheses needed by the scalar construction are preserved
with the original D and DD, whose growth and derivative bounds are unchanged. -/
theorem h1_sections
    {a : ℝ × ℝ→ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (r : ScalarLipschitzRepresentative a T lo hi K)
    (D DD : ℝ × ℝ→ℝ)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x=>a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x=>r.coefficient (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x))) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T),Continuous (fun x=>r.coefficient (t,x))) :=
  ⟨r.weak_derivative_sections D DD hsec,ae_of_all _ r.continuous_spatial⟩

end ScalarLipschitzRepresentative
end
end LSV
