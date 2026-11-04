import LSV.GaussianKernelLowerBound
import LSV.GaussianSignedKernelIntegration
import LSV.ScalarSignedParametrixLocalPositivity

open MeasureTheory Set
open scoped NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The concrete parametrix supplies every quantitative chaining budget.
Only its global sign and transition composition remain explicit in this
analytic adapter; product integrability and the near-diagonal estimate
are consequences of the coefficient assumptions. -/
theorem scalarSignedParametrix_quantitative_chaining
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ)
    (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (hpos : ∀ s t,0≤s → s<t → t≤T → ∀ x y,
      0≤scalarSignedParametrix a ((s,t),(x,y)))
    (hcompose : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
      scalarSignedParametrix a ((s,t),(x,y))=
        ∫ z,scalarSignedParametrix a ((s,u),(x,z))*
          scalarSignedParametrix a ((u,t),(z,y))) :
    ScalarKernelQuantitativeHypotheses
      (fun s t x y=>scalarSignedParametrix a ((s,t),(x,y))) T
      (scalarSignedNearDiagonalTime lo hi T 1 K) 1
      (scalarFrozenNearDiagonalConstant lo hi T 1/2) := by
  refine ⟨scalarSignedNearDiagonalTime_pos lo hi T 1 K hhi,
    by norm_num,div_pos (scalarFrozenNearDiagonalConstant_pos lo hi T 1 hhi)
      (by norm_num),hpos,?_,hcompose,?_⟩
  · intro s u t hs hsu hut ht x y
    exact scalarSignedParametrix_composition_integrable a ha lo hi T hlo hhi hb K hK
      s u t x y hs hsu hut ht
  · intro s t hs hst ht hsmall x y hxy
    have h := scalarSignedParametrix_near_diagonal_lower a ha lo hi T 1 hlo
      (by norm_num) hb K hK s t x y hs hst ht hsmall hxy
    convert h using 1 <;> ring

/-- A genuine global Gaussian lower bound for the concrete signed
parametrix, conditional only on its sign and Chapman--Kolmogorov
identity. No final density, Gaussian lower bound, integrability of the
composition, or transition law is assumed by this adapter. -/
theorem scalarSignedParametrix_global_gaussian_lower_of_transition
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ)
    (hlo : 0<lo) (hhi : 0<hi)
    (hb : ∀ u∈Icc 0 T,∀ z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀ u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (hpos : ∀ s t,0≤s → s<t → t≤T → ∀ x y,
      0≤scalarSignedParametrix a ((s,t),(x,y)))
    (hcompose : ∀ s u t,0≤s → s<u → u<t → t≤T → ∀ x y,
      scalarSignedParametrix a ((s,t),(x,y))=
        ∫ z,scalarSignedParametrix a ((s,u),(x,z))*
          scalarSignedParametrix a ((u,t),(z,y))) :
    ∃ c C : ℝ,0<c ∧ 0<C ∧ ∀ s t x y,0≤s → s<t → t≤T →
      c/Real.sqrt (t-s)*Real.exp (-C*|x-y|^2/(t-s))≤
        scalarSignedParametrix a ((s,t),(x,y)) := by
  exact (scalarSignedParametrix_quantitative_chaining a ha lo hi T hlo hhi hb K hK
    hpos hcompose).global_gaussian_lower

end
end LSV
