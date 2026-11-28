import LSV.PlanarEulerAdjointDriftCorrection
import LSV.PlanarAdjointGaussianMoments
import LSV.SpatialC2JetLinearity
import LSV.PlanarGaussianTaylorRemainder

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- The six raw moments after normalizing a cell displacement by sqrt h.
The h b_i b_j term is retained; it is not part of the covariance. -/
def planarNormalizedAdjointMoments (h : ℝ) (b : Fin 2 → (ℝ × ℝ) → ℝ)
    (a : Fin 3 → (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) → ℝ) :
    Fin 6 → (ℝ × ℝ) → ℝ :=
  ![p, fun x => Real.sqrt h*(b 0 x*p x), fun x => Real.sqrt h*(b 1 x*p x),
    fun x => a 0 x*p x+h*(b 0 x*b 0 x*p x),
    fun x => a 1 x*p x+h*(b 0 x*b 1 x*p x),
    fun x => a 2 x*p x+h*(b 1 x*b 1 x*p x)]

/-- The explicit triangular profile has exactly these raw moments.
Only its genuine covariance factorisation is used. -/
theorem planar_normalized_profile_moments
    (h : ℝ) (hh : 0 ≤ h) (b : Fin 2 → (ℝ × ℝ) → ℝ)
    (a L : Fin 3 → (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) → ℝ)
    (hL : ∀x, L 0 x ≠ 0 ∧ L 2 x ≠ 0 ∧ (L 0 x)^2=a 0 x ∧
      L 0 x*L 1 x=a 1 x ∧ (L 1 x)^2+(L 2 x)^2=a 2 x)
    (i : Fin 6) (x : ℝ × ℝ) :
    Integrable (fun z => planarAdjointGaussianSource p
      (fun y => Real.sqrt h*b 0 y) (fun y => Real.sqrt h*b 1 y)
      (L 0) (L 1) (L 2) x z*planarAdjointMomentMonomial i z) volume ∧
    (∫z, planarAdjointGaussianSource p
      (fun y => Real.sqrt h*b 0 y) (fun y => Real.sqrt h*b 1 y)
      (L 0) (L 1) (L 2) x z*planarAdjointMomentMonomial i z)=
      planarNormalizedAdjointMoments h b a p i x := by
  obtain ⟨hl0,hl2,hxx,hxy,hyy⟩ := hL x
  have hm := planarAdjointGaussianSource_moments p
    (fun y => Real.sqrt h*b 0 y) (fun y => Real.sqrt h*b 1 y)
    (L 0) (L 1) (L 2) x hl0 hl2 i
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hs := Real.sq_sqrt hh
  fin_cases i <;> norm_num [planarAdjointMomentValues,planarNormalizedAdjointMoments,
    mul_pow,hs,hxx,hxy,hyy]
  all_goals ring_nf
  all_goals rw [hs] <;> ring

/-- The integrated Taylor coefficients, expressed as derivatives of the
six raw moments. -/
def planarAdjointMomentTaylor (h : ℝ) (m : Fin 6 → (ℝ × ℝ) → ℝ)
    (x : ℝ × ℝ) : ℝ :=
  m 0 x-Real.sqrt h*(partialX (m 1) x+partialY (m 2) x)+
    h/2*(partialX (partialX (m 3)) x+2*partialY (partialX (m 4)) x+
      partialY (partialY (m 5)) x)

/-- Identification of the actual low-order Taylor polynomial with the
forward generator, including the exact order-h² drift-square correction. -/
theorem planar_normalized_moment_adjoint_identity
    (h : ℝ) (hh : 0 ≤ h) (b : Fin 2 → (ℝ × ℝ) → ℝ)
    (a : Fin 3 → (ℝ × ℝ) → ℝ) (p : (ℝ × ℝ) → ℝ)
    (hb : ∀i, ContDiff ℝ 2 (b i)) (ha : ∀i, ContDiff ℝ 2 (a i))
    (hp : ContDiff ℝ 2 p) (x : ℝ × ℝ) :
    planarAdjointMomentTaylor h (planarNormalizedAdjointMoments h b a p) x=
      p x+h*spatialAdjointDensity b a p x+
        h^2*spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance b) p x := by
  have hbp (i : Fin 2) := (hb i).mul hp
  have hap (i : Fin 3) := (ha i).mul hp
  have hbbp (i j : Fin 2) := ((hb i).mul (hb j)).mul hp
  have hlin (i : Fin 2) (j : Fin 6) := spatialTestJet_c2_const_mul
    (Real.sqrt h) (fun y => b i y*p y) (hbp i) j x
  have hquad (i : Fin 3) (u v : Fin 2) (j : Fin 6) :
      spatialTestJet (fun y => a i y*p y+h*(b u y*b v y*p y)) j x=
      spatialTestJet (fun y => a i y*p y) j x+
        h*spatialTestJet (fun y => b u y*b v y*p y) j x := by
    rw [spatialTestJet_c2_add _ _ (hap i) (contDiff_const.mul (hbbp u v)),
      spatialTestJet_c2_const_mul h _ (hbbp u v)]
  change p x-Real.sqrt h*(spatialTestJet (fun y => Real.sqrt h*(b 0 y*p y)) 1 x+
      spatialTestJet (fun y => Real.sqrt h*(b 1 y*p y)) 2 x)+
    h/2*(spatialTestJet (fun y => a 0 y*p y+h*(b 0 y*b 0 y*p y)) 3 x+
      2*spatialTestJet (fun y => a 1 y*p y+h*(b 0 y*b 1 y*p y)) 4 x+
      spatialTestJet (fun y => a 2 y*p y+h*(b 1 y*b 1 y*p y)) 5 x)=_

  rw [hlin 0 1,hlin 1 2,hquad 0 0 0 3,hquad 1 0 1 4,hquad 2 1 1 5]
  have hz : partialX (fun _ : ℝ × ℝ => (0:ℝ)) x=0 := by simp [partialX]
  have hz' : partialY (fun _ : ℝ × ℝ => (0:ℝ)) x=0 := by simp [partialY]
  change p x-Real.sqrt h*(Real.sqrt h*partialX (fun y => b 0 y*p y) x+
    Real.sqrt h*partialY (fun y => b 1 y*p y) x)+h/2*
    ((partialX (partialX (fun y => a 0 y*p y)) x+h*partialX (partialX (fun y => b 0 y*b 0 y*p y)) x)+
    2*(partialY (partialX (fun y => a 1 y*p y)) x+h*partialY (partialX (fun y => b 0 y*b 1 y*p y)) x)+
    (partialY (partialY (fun y => a 2 y*p y)) x+h*partialY (partialY (fun y => b 1 y*b 1 y*p y)) x))=_
  simp only [spatialAdjointDensity,zero_mul,hz,hz']
  change _=p x+h*(-partialX (fun y => b 0 y*p y) x-partialY (fun y => b 1 y*p y) x+
    partialX (partialX (fun y => a 0 y*p y)) x/2+partialY (partialX (fun y => a 1 y*p y)) x+
    partialY (partialY (fun y => a 2 y*p y)) x/2)+h^2*(-0-0+
    partialX (partialX (fun y => b 0 y*b 0 y*p y)) x/2+
    partialY (partialX (fun y => b 0 y*b 1 y*p y)) x+
    partialY (partialY (fun y => b 1 y*b 1 y*p y)) x/2)
  ring_nf
  rw [Real.sq_sqrt hh]
  ring

end
end LSV
