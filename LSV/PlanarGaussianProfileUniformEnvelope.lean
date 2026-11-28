import LSV.PlanarGaussianProfileEnvelope
import LSV.ScalarCompactC3Composition

open Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- A uniform C3 budget of the reciprocal is derived from the actual
positive compact range of the pivot. No reciprocal derivative is assumed. -/
theorem gaussianProfileC3_inverse_uniform_bound (δ M K : ℝ)
    (hδ : 0<δ) (hK : 0≤K) :
    ∃I : ℝ, 0≤I ∧ ∀f : (ℝ × ℝ) → ℝ,
      GaussianProfileC3Bound f K → (∀x, δ≤f x ∧ f x≤M) →
      GaussianProfileC3Bound (fun x => (f x)⁻¹) I := by
  have hg : ContDiffOn ℝ 3 (fun u : ℝ => u⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun u hu => ne_of_gt hu)
  obtain ⟨B,hB,hcomp⟩ := scalar_compact_C3_composition_bound
    (E:=ℝ × ℝ) (fun u : ℝ => u⁻¹) (Ioi 0) (Icc δ M)
    isOpen_Ioi isCompact_Icc (fun u hu => hδ.trans_le hu.1) hg
  refine ⟨B*(K+1)^3,by positivity,?_⟩
  intro f hf hr
  have hfs : Set.range f ⊆ Icc δ M := by
    rintro u ⟨x,rfl⟩
    exact hr x
  obtain ⟨hs,hb⟩ := hcomp f hf.smooth hfs K hK (fun n hn x => hf.bound x n hn)
  refine ⟨?_,?_⟩
  · simpa only [Function.comp_def] using hs
  · intro x n hn
    simpa only [Function.comp_def] using hb n hn x

/-- Uniform polynomial-Gaussian control of the genuine spatial derivatives
of a triangular Gaussian density. The constants are chosen before the five
parameter fields, and depend only on their common C3 budget, value budget,
and positive lower bound for the two diagonal pivots. -/
theorem planarTriangularGaussianDensity_uniform_derivative_envelope
    (δ M K : ℝ) (hδ : 0<δ) (hM : 0≤M) (hK : 0≤K) :
    ∃C γ : ℝ, 0<C ∧ 0<γ ∧
      ∀mx my a b c : (ℝ × ℝ) → ℝ,
      GaussianProfileC3Bound mx K → GaussianProfileC3Bound my K →
      GaussianProfileC3Bound a K → GaussianProfileC3Bound b K →
      GaussianProfileC3Bound c K →
      (∀x, δ≤a x ∧ δ≤c x) →
      (∀x, |mx x|≤M ∧ |my x|≤M ∧ |a x|≤M ∧ |b x|≤M ∧ |c x|≤M) →
      ∀z x : ℝ × ℝ, ∀n : ℕ, n≤3 →
      ‖iteratedFDeriv ℝ n
        (fun y => planarTriangularGaussianDensity (mx y) (my y) (a y) (b y) (c y) z) x‖ ≤
        C*(1+‖z‖)^6*Real.exp (-γ*‖z‖^2) := by
  obtain ⟨I,hI,hi⟩ := gaussianProfileC3_inverse_uniform_bound δ M K hδ hK
  refine ⟨planarGaussianEnvelopeConstant K I,1/(6*(1+M)^2),?_,by positivity,?_⟩
  · unfold planarGaussianEnvelopeConstant planarGaussianQuadraticC3Budget
    positivity
  · intro mx my a b c hmx hmy ha hb hc hlow hval
    have hia := hi a ha (fun x => ⟨(hlow x).1,(le_abs_self _).trans (hval x).2.2.1⟩)
    have hic := hi c hc (fun x => ⟨(hlow x).2,(le_abs_self _).trans (hval x).2.2.2.2⟩)
    exact planarTriangularGaussianDensity_derivative_envelope_of_inverse_bounds
      mx my a b c K I M hmx hmy hb hia hic
      (fun x => hδ.trans_le (hlow x).1) (fun x => hδ.trans_le (hlow x).2) hM hval

end
end LSV
