import LSV.PlanarAdjointMomentExpansion
import LSV.PlanarAdjointMomentDifferentiation

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Coordinate expansion of the actual Hessian needs only C2. -/
theorem planar_second_coordinates_C2 (f : (ℝ × ℝ) → ℝ)
    (hf : ContDiff ℝ 2 f) (x v : ℝ × ℝ) :
    planarSecondDifferential f x v v=
      partialX (partialX f) x*v.1^2+2*partialY (partialX f) x*(v.1*v.2)+
        partialY (partialY f) x*v.2^2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiable (by norm_num) x
  have hxx := spatialDirectionalPartial_twice_eq_fderiv f x (1,0) (1,0) hd
  have hyx := spatialDirectionalPartial_twice_eq_fderiv f x (1,0) (0,1) hd
  have hyy := spatialDirectionalPartial_twice_eq_fderiv f x (0,1) (0,1) hd
  change partialX (partialX f) x=planarSecondDifferential f x (1,0) (1,0) at hxx
  change partialY (partialX f) x=planarSecondDifferential f x (0,1) (1,0) at hyx
  change partialY (partialY f) x=planarSecondDifferential f x (0,1) (0,1) at hyy
  have hs : planarSecondDifferential f x (1,0) (0,1)=
      planarSecondDifferential f x (0,1) (1,0) :=
    hf.contDiffAt.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  have hv : v=v.1 • (1,0)+v.2 • (0,1) := by ext <;> simp
  rw [hxx,hyx,hyy]
  conv_lhs => rw [hv]
  simp only [planarSecondDifferential,map_add,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold planarSecondDifferential at hs
  rw [hs]
  ring

/-- Contraction of the differentiated moments gives the genuine integrated
linear and quadratic Taylor terms, with their integrability. The subsequent
Gaussian application supplies the moment identities by differentiation under
the integral; they are isolated here to keep this finite-dimensional algebra reusable. -/
theorem planar_profile_integrated_differentials
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ∀z, ContDiff ℝ 2 (fun x => F x z))
    (m : Fin 6 → (ℝ × ℝ) → ℝ)
    (hj : ∀i j x, Integrable (fun z => planarAdjointMomentMonomial i z*
      spatialTestJet (fun y => F y z) j x) volume ∧
      (∫z, planarAdjointMomentMonomial i z*spatialTestJet (fun y => F y z) j x)=
        spatialTestJet (m i) j x) (x : ℝ × ℝ) :
    Integrable (F x) volume ∧ (∫z,F x z)=m 0 x ∧
    Integrable (fun z => fderiv ℝ (fun y => F y z) x z) volume ∧
    (∫z, fderiv ℝ (fun y => F y z) x z)=partialX (m 1) x+partialY (m 2) x ∧
    Integrable (fun z => planarSecondDifferential (fun y => F y z) x z z) volume ∧
    (∫z, planarSecondDifferential (fun y => F y z) x z z)=
      partialX (partialX (m 3)) x+2*partialY (partialX (m 4)) x+
        partialY (partialY (m 5)) x := by
  have h0 := hj 0 0 x
  have h1 := hj 1 1 x
  have h2 := hj 2 2 x
  have h3 := hj 3 3 x
  have h4 := hj 4 4 x
  have h5 := hj 5 5 x
  simp only [planarAdjointMomentMonomial,spatialTestJet] at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  have e1 : (fun z => fderiv ℝ (fun y => F y z) x z)=
      fun z => z.1*partialX (fun y => F y z) x+z.2*partialY (fun y => F y z) x := by
    funext z
    rw [planar_first_coordinates]
    ring
  have e2 : (fun z => planarSecondDifferential (fun y => F y z) x z z)=
      fun z => z.1^2*partialX (partialX (fun y => F y z)) x+
        2*(z.1*z.2*partialY (partialX (fun y => F y z)) x)+
        z.2^2*partialY (partialY (fun y => F y z)) x := by
    funext z
    rw [planar_second_coordinates_C2 _ (hF z)]
    ring
  refine ⟨h0.1,h0.2,?_,?_,?_,?_⟩
  · rw [e1]; exact h1.1.add h2.1
  · rw [e1,integral_add h1.1 h2.1,h1.2,h2.2]
  · rw [e2]; exact (h3.1.add (h4.1.const_mul 2)).add h5.1
  · rw [e2,integral_add (h3.1.add (h4.1.const_mul 2)) h5.1,
      integral_add h3.1 (h4.1.const_mul 2),integral_const_mul,h3.2,h4.2,h5.2]

/-- The three integrated terms in the source-coordinate Taylor formula. -/
theorem planar_profile_integrated_taylor
    (F : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (hF : ∀z, ContDiff ℝ 2 (fun x => F x z))
    (m : Fin 6 → (ℝ × ℝ) → ℝ)
    (hj : ∀i j x, Integrable (fun z => planarAdjointMomentMonomial i z*
      spatialTestJet (fun y => F y z) j x) volume ∧
      (∫z, planarAdjointMomentMonomial i z*spatialTestJet (fun y => F y z) j x)=
        spatialTestJet (m i) j x) (h : ℝ) (hh : 0≤h) (x : ℝ × ℝ) :
    (∫z,F x z)-Real.sqrt h*(∫z,fderiv ℝ (fun y => F y z) x z)+
      h/2*(∫z,planarSecondDifferential (fun y => F y z) x z z)=
      planarAdjointMomentTaylor h m x := by
  have he := planar_profile_integrated_differentials F hF m hj x
  rw [he.2.1,he.2.2.2.1,he.2.2.2.2.2]
  rfl

end
end LSV
