import LSV.Classical.WholeSpaceGaussianAdjointMoments
import LSV.Classical.WholeSpaceGaussianMomentDifferentiation
import LSV.Classical.WholeSpaceGaussianTaylorIntegrated

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace LSV
noncomputable section

theorem planar_second_partial_coordinates_c2 (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (x v w : ℝ × ℝ) :
    fderiv ℝ (fun z => fderiv ℝ φ z w) x v = planarSecondDifferential φ x v w := by
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (show (1:ℕ∞ω)+1≤2 by norm_num)).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp [planarSecondDifferential]

/-- The Hessian coefficients coincide with the existing spatial test jets;
the two mixed coefficients agree by symmetry of the second derivative. -/
theorem planar_second_coordinates_c2 (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (x v : ℝ × ℝ) :
    planarSecondDifferential φ x v v =
      partialX (partialX φ) x*v.1^2 +
      2*partialY (partialX φ) x*(v.1*v.2) +
      partialY (partialY φ) x*v.2^2 := by
  have hxx : partialX (partialX φ) x = planarSecondDifferential φ x (1,0) (1,0) :=
    planar_second_partial_coordinates_c2 φ hφ x (1,0) (1,0)
  have hyx : partialY (partialX φ) x = planarSecondDifferential φ x (0,1) (1,0) :=
    planar_second_partial_coordinates_c2 φ hφ x (0,1) (1,0)
  have hyy : partialY (partialY φ) x = planarSecondDifferential φ x (0,1) (0,1) :=
    planar_second_partial_coordinates_c2 φ hφ x (0,1) (0,1)
  have hs : planarSecondDifferential φ x (1,0) (0,1) =
      planarSecondDifferential φ x (0,1) (1,0) :=
    hφ.contDiffAt.isSymmSndFDerivAt (by norm_num) (1,0) (0,1)
  have hv : v = v.1 • (1,0) + v.2 • (0,1) := by ext <;> simp
  rw [hxx,hyx,hyy]
  conv_lhs => rw [hv]
  simp only [planarSecondDifferential,map_add,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  unfold planarSecondDifferential at hs
  rw [hs]
  ring


namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ × ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The integrated Taylor expansion of the actual transported profile. -/
theorem normalizedEulerGaussianSource_integrated_taylor
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ)))
    (ε : ℝ) (hε : 0<ε) (n : ℕ) (t h : ℝ) (ht : t∈Icc 0 d.T) (hh : 0<h)
    (hhT : h≤d.T) :
    let F := C.normalizedEulerGaussianSource H ε n t h
    ∀ᵐx ∂volume, (∫z, F (x-Real.sqrt h • z) z) =
      planarAdjointMomentTaylor h
        (fun i y => ∫z, F y z * planarAdjointMomentMonomial i z) x +
      ∫z, planarAdjointSourceRemainder F (Real.sqrt h) x z := by
  let F := C.normalizedEulerGaussianSource H ε n t h
  let m (i : Fin 6) (y : ℝ × ℝ) := ∫z, F y z * planarAdjointMomentMonomial i z
  obtain ⟨Q,_,hR⟩ := C.normalizedEulerGaussianSource_uniform_remainder_L1 H hlampos hi₀ ε hε n
  filter_upwards [(hR t ht h hh hhT (Real.sqrt h)).2.1] with x hRi
  have hd (i : Fin 6) (v u : ℝ × ℝ) :=
    C.normalizedEulerGaussianMoment_directional_derivatives H hlampos hi₀ ε hε n t h ht hh hhT i v u x
  have hm (i : Fin 6) : (fun y => ∫z, planarAdjointMomentMonomial i z * F y z) = m i := by
    funext y
    simp only [m,mul_comm]
  let X : ℝ × ℝ := (1,0)
  let Y : ℝ × ℝ := (0,1)
  let f₁ := fun z : ℝ × ℝ => z.1 * partialX (fun y => F y z) x
  let f₂ := fun z : ℝ × ℝ => z.2 * partialY (fun y => F y z) x
  let f₃ := fun z : ℝ × ℝ => z.1^2 * partialX (partialX (fun y => F y z)) x
  let f₄ := fun z : ℝ × ℝ => (z.1*z.2) * partialY (partialX (fun y => F y z)) x
  let f₅ := fun z : ℝ × ℝ => z.2^2 * partialY (partialY (fun y => F y z)) x
  have h₁ : Integrable f₁ volume ∧ (∫z,f₁ z)=partialX (m 1) x :=
    ⟨(hd 1 X X).1, (congrArg (fun f => spatialDirectionalPartial X f x) (hm 1)).symm.trans
      (hd 1 X X).2.2.1 |>.symm⟩
  have h₂ : Integrable f₂ volume ∧ (∫z,f₂ z)=partialY (m 2) x :=
    ⟨(hd 2 Y Y).1, (congrArg (fun f => spatialDirectionalPartial Y f x) (hm 2)).symm.trans
      (hd 2 Y Y).2.2.1 |>.symm⟩
  have h₃ : Integrable f₃ volume ∧ (∫z,f₃ z)=partialX (partialX (m 3)) x :=
    ⟨(hd 3 X X).2.1, (congrArg (fun f => spatialDirectionalPartial X (spatialDirectionalPartial X f) x)
      (hm 3)).symm.trans (hd 3 X X).2.2.2 |>.symm⟩
  have h₄ : Integrable f₄ volume ∧ (∫z,f₄ z)=partialY (partialX (m 4)) x :=
    ⟨(hd 4 X Y).2.1, (congrArg (fun f => spatialDirectionalPartial Y (spatialDirectionalPartial X f) x)
      (hm 4)).symm.trans (hd 4 X Y).2.2.2 |>.symm⟩
  have h₅ : Integrable f₅ volume ∧ (∫z,f₅ z)=partialY (partialY (m 5)) x :=
    ⟨(hd 5 Y Y).2.1, (congrArg (fun f => spatialDirectionalPartial Y (spatialDirectionalPartial Y f) x)
      (hm 5)).symm.trans (hd 5 Y Y).2.2.2 |>.symm⟩
  have h₀ : Integrable (F x) volume ∧ (∫z,F x z)=m 0 x := by
    have hu := C.normalizedEulerGaussianSource_raw_moments H hlampos hi₀ ε hε n t h hh 0 x
    have hep (z : ℝ × ℝ) : planarAdjointMomentMonomial 0 z=1 := rfl
    simpa only [m, F, hep, mul_one] using And.intro hu.1 (rfl :
      (∫z, C.normalizedEulerGaussianSource H ε n t h x z * planarAdjointMomentMonomial 0 z) = _)
  let R := planarAdjointSourceRemainder F (Real.sqrt h) x
  let U := fun z => Real.sqrt h*(f₁ z+f₂ z)
  let V := fun z => h/2*(f₃ z+(2:ℝ)*f₄ z+f₅ z)
  have hUi : Integrable U volume := (h₁.1.add h₂.1).const_mul _
  have hVi : Integrable V volume := ((h₃.1.add (h₄.1.const_mul 2)).add h₅.1).const_mul _
  have he (z : ℝ × ℝ) : F (x-Real.sqrt h • z) z = (F x z-U z+V z)+R z := by
    have hs := (C.normalizedEulerGaussianSource_C3_compact H hlampos hi₀ ε hε n t h ht.1 hh hhT z).1
    dsimp only [R,U,V,f₁,f₂,f₃,f₄,f₅,planarAdjointSourceRemainder]
    rw [planar_first_coordinates,planar_second_coordinates_c2 _ (hs.of_le (by norm_num)),
      Real.sq_sqrt hh.le]
    ring
  have hU : (∫z,U z) = Real.sqrt h*(partialX (m 1) x+partialY (m 2) x) := by
    dsimp only [U]
    rw [integral_const_mul,integral_add h₁.1 h₂.1,h₁.2,h₂.2]
  have hV : (∫z,V z) =
      h/2*(partialX (partialX (m 3)) x+2*partialY (partialX (m 4)) x+
      partialY (partialY (m 5)) x) := by
    dsimp only [V]
    have ha := integral_add (h₃.1.add (h₄.1.const_mul 2)) h₅.1
    have hb := integral_add h₃.1 (h₄.1.const_mul 2)
    simp only [Pi.add_apply] at ha hb
    rw [integral_const_mul,ha,hb,integral_const_mul,h₃.2,h₄.2,h₅.2]
  change (∫z,F (x-Real.sqrt h • z) z) = planarAdjointMomentTaylor h m x+∫z,R z
  calc
    _ = ∫z,(F x z-U z+V z)+R z := integral_congr_ae (ae_of_all _ he)
    _ = _ := by
      have hRi' : Integrable R volume := hRi
      have ha := integral_add ((h₀.1.sub hUi).add hVi) hRi'
      have hb := integral_add (h₀.1.sub hUi) hVi
      have hc := integral_sub h₀.1 hUi
      simp only [Pi.add_apply,Pi.sub_apply] at ha hb hc
      rw [ha,hb,hc,h₀.2,hU,hV]
      rfl

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
