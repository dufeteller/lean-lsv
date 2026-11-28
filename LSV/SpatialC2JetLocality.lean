import LSV.SpatialAdjointJetExpansion
import LSV.SpatialGaussianTestConvolution
import LSV.CompactSpatialPeriodization

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

/-- All six spatial jets are local, including for functions whose
derivatives are defined by the total `fderiv` convention. -/
theorem spatialTestJet_eq_of_eventuallyEq {f g : ℝ×ℝ→ℝ} {z : ℝ×ℝ}
    (h : f=ᶠ[𝓝 z]g) (i : Fin 6) : spatialTestJet f i z=spatialTestJet g i z := by
  fin_cases i
  · exact h.eq_of_nhds
  · exact (partialX_eventuallyEq h).eq_of_nhds
  · exact (partialY_eventuallyEq h).eq_of_nhds
  · exact (partialX_eventuallyEq (partialX_eventuallyEq h)).eq_of_nhds
  · exact (partialY_eventuallyEq (partialX_eventuallyEq h)).eq_of_nhds
  · exact (partialY_eventuallyEq (partialY_eventuallyEq h)).eq_of_nhds

theorem spatialDirectionalPartial_continuous (v : ℝ×ℝ) (f : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 1 f) : Continuous (spatialDirectionalPartial v f) :=
  ((hf.fderiv_right (show (0:ℕ∞ω)+1≤1 by norm_num)).clm_apply contDiff_const).continuous

/-- C2 suffices for continuity and, with compact support, integrability
of every jet used by the forward operator. -/
theorem spatialTestJet_c2_continuous (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 2 f)
    (i : Fin 6) : Continuous (spatialTestJet f i) := by
  fin_cases i
  · exact hf.continuous
  · exact spatialDirectionalPartial_continuous (1,0) f (hf.of_le (by norm_num))
  · exact spatialDirectionalPartial_continuous (0,1) f (hf.of_le (by norm_num))
  · exact spatialDirectionalPartial_continuous (1,0) _
      (spatialDirectionalPartial_contDiff_one (1,0) f hf)
  · exact spatialDirectionalPartial_continuous (0,1) _
      (spatialDirectionalPartial_contDiff_one (1,0) f hf)
  · exact spatialDirectionalPartial_continuous (0,1) _
      (spatialDirectionalPartial_contDiff_one (0,1) f hf)

theorem spatialTestJet_c2_integrable (f : ℝ×ℝ→ℝ) (hf : ContDiff ℝ 2 f)
    (hc : HasCompactSupport f) (i : Fin 6) : Integrable (spatialTestJet f i) volume :=
  (spatialTestJet_c2_continuous f hf i).integrable_of_hasCompactSupport
    (spatialTestJet_compact f hc i)

theorem spatialTestJet_tsupport_subset (f : ℝ×ℝ→ℝ) (i : Fin 6) :
    tsupport (spatialTestJet f i)⊆tsupport f := by
  fin_cases i
  · exact Subset.rfl
  · exact tsupport_fderiv_apply_subset ℝ (1,0)
  · exact tsupport_fderiv_apply_subset ℝ (0,1)
  · exact (tsupport_fderiv_apply_subset ℝ (1,0)).trans
      (tsupport_fderiv_apply_subset ℝ (1,0))
  · exact (tsupport_fderiv_apply_subset ℝ (0,1)).trans
      (tsupport_fderiv_apply_subset ℝ (1,0))
  · exact (tsupport_fderiv_apply_subset ℝ (0,1)).trans
      (tsupport_fderiv_apply_subset ℝ (0,1))

/-- Local replacement of the density in the genuine divergence-form
adjoint. No derivative or product identity is assumed. -/
theorem spatialAdjointDensity_eq_of_eventuallyEq
    (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ)
    {p q : ℝ×ℝ→ℝ} {z : ℝ×ℝ} (h : p=ᶠ[𝓝 z]q) :
    spatialAdjointDensity b a p z=spatialAdjointDensity b a q z := by
  have hb (i : Fin 2) : (fun y=>b i y*p y)=ᶠ[𝓝 z](fun y=>b i y*q y) := by
    filter_upwards [h] with y hy
    rw [hy]
  have ha (i : Fin 3) : (fun y=>a i y*p y)=ᶠ[𝓝 z](fun y=>a i y*q y) := by
    filter_upwards [h] with y hy
    rw [hy]
  change -spatialTestJet (fun y=>b 0 y*p y) 1 z-
    spatialTestJet (fun y=>b 1 y*p y) 2 z+
    spatialTestJet (fun y=>a 0 y*p y) 3 z/2+
    spatialTestJet (fun y=>a 1 y*p y) 4 z+
    spatialTestJet (fun y=>a 2 y*p y) 5 z/2=_
  simp only [spatialTestJet_eq_of_eventuallyEq (hb 0),
    spatialTestJet_eq_of_eventuallyEq (hb 1),
    spatialTestJet_eq_of_eventuallyEq (ha 0),
    spatialTestJet_eq_of_eventuallyEq (ha 1),
    spatialTestJet_eq_of_eventuallyEq (ha 2)]
  rfl

theorem spatialAdjointDensity_c2_integrable
    (b : Fin 2→ℝ×ℝ→ℝ) (a : Fin 3→ℝ×ℝ→ℝ) (p : ℝ×ℝ→ℝ)
    (hb : ∀i,ContDiff ℝ 2 (b i)) (ha : ∀i,ContDiff ℝ 2 (a i))
    (hp : ContDiff ℝ 2 p) (hc : HasCompactSupport p) :
    Integrable (spatialAdjointDensity b a p) volume := by
  have hbi (i : Fin 2) (j : Fin 6) :=
    spatialTestJet_c2_integrable (fun y=>b i y*p y) ((hb i).mul hp) hc.mul_left j
  have hai (i : Fin 3) (j : Fin 6) :=
    spatialTestJet_c2_integrable (fun y=>a i y*p y) ((ha i).mul hp) hc.mul_left j
  exact (((((hbi 0 1).neg.sub (hbi 1 2)).add ((hai 0 3).div_const 2)).add
    (hai 1 4)).add ((hai 2 5).div_const 2))

end
end LSV
