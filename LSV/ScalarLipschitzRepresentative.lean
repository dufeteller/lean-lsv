import LSV.OriginalScalarLipschitz
import LSV.ScalarFrozenGaussianJointMeasurable

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A Borel representative with a common spatial Lipschitz constant at
every time. Equality with the input coefficient holds outside one common
null set of times, for every spatial point simultaneously. -/
structure ScalarLipschitzRepresentative (a : ℝ × ℝ → ℝ) (T lo hi : ℝ) (K : ℝ≥0) where
  coefficient : ℝ × ℝ → ℝ
  measurable : Measurable coefficient
  bounds : ∀ t x,lo≤coefficient (t,x) ∧ coefficient (t,x)≤hi
  lipschitz : ∀ t,LipschitzWith K (fun x=>coefficient (t,x))
  equal_ae : ∀ᵐ t ∂volume.restrict (Icc 0 T),∀ x,coefficient (t,x)=a (t,x)

/-- The all-time Lipschitz representative is constructed by a measurable
null-set modification. Thus the parametrix's pointwise bounds do not add
an all-time regularity hypothesis to H1. -/
theorem scalar_exists_lipschitz_representative
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (T lo hi : ℝ) (hlohi : lo≤hi)
    (hb : ∀ t∈Icc 0 T,∀ x,lo≤a (t,x) ∧ a (t,x)≤hi)
    (K : ℝ≥0) (hK : ∀ᵐ t ∂volume.restrict (Icc 0 T),LipschitzWith K (fun x=>a (t,x))) :
    Nonempty (ScalarLipschitzRepresentative a T lo hi K) := by
  classical
  have he : ∀ᵐ t ∂volume,t∈Icc 0 T → LipschitzWith K (fun x=>a (t,x)) :=
    (ae_restrict_iff' measurableSet_Icc).mp hK
  have hn : volume {t : ℝ | t∈Icc 0 T ∧ ¬LipschitzWith K (fun x=>a (t,x))}=0 := by
    simpa only [not_imp] using (ae_iff.mp he)
  obtain ⟨N,hsub,hNm,hN⟩ := exists_measurable_superset_of_null hn
  let c : ℝ × ℝ → ℝ := fun z=>if z.1∈Icc 0 T ∧ z.1∉N then a z else lo
  have hset : MeasurableSet {z : ℝ × ℝ | z.1∈Icc 0 T ∧ z.1∉N} :=
    ((measurableSet_Icc.preimage measurable_fst).inter ((hNm.preimage measurable_fst).compl))
  have hc : Measurable c := ha.ite hset measurable_const
  have hca : ∀ᵐ t ∂volume.restrict (Icc 0 T),∀ x,c (t,x)=a (t,x) := by
    have hnot : ∀ᵐ t ∂volume,t∉N := by simpa [ae_iff] using hN
    filter_upwards [ae_restrict_of_ae hnot,ae_restrict_mem measurableSet_Icc] with t ht hT
    intro x
    dsimp only [c]
    rw [ite_eq_left (show t∈Icc 0 T ∧ t∉N from ⟨hT,ht⟩)]
  refine ⟨⟨c,hc,?_,?_,hca⟩⟩
  · intro t x
    by_cases ht : t∈Icc 0 T ∧ t∉N
    · simpa only [c,ite_eq_left ht] using hb t ht.1 x
    · simp only [c,ite_eq_right ht]
      exact ⟨le_rfl,hlohi⟩
  · intro t
    by_cases ht : t∈Icc 0 T ∧ t∉N
    · have hl : LipschitzWith K (fun x=>a (t,x)) := by
        by_contra h
        exact ht.2 (hsub ⟨ht.1,h⟩)
      simpa only [c,ite_eq_left ht] using hl
    · simpa only [c,ite_eq_right ht] using (LipschitzWith.const lo).weaken (show 0≤K from bot_le)

namespace ScalarLipschitzRepresentative

/-- Null-set modification in time leaves the actual integrated variances
unchanged at every pair of times in the horizon and every terminal point. -/
theorem variance_eq {a : ℝ × ℝ → ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (d : ScalarLipschitzRepresentative a T lo hi K)
    (s t y : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    scalarFrozenVariance d.coefficient s t y=scalarFrozenVariance a s t y := by
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : uIoc s t⊆Icc 0 T := by
    rw [uIoc_of_le hst]
    exact fun u hu=>⟨hs.trans hu.1.le,hu.2.trans ht⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub d.equal_ae] with u hu
  exact hu y

/-- The weak generator integral against any curve of measures is invariant
under this modification; no density of the curve is required. -/
theorem generator_integral_eq {a : ℝ × ℝ → ℝ} {T lo hi : ℝ} {K : ℝ≥0}
    (d : ScalarLipschitzRepresentative a T lo hi K)
    (q : ℝ → Measure ℝ) (f : ℝ → ℝ) (t : ℝ) (ht : t∈Icc 0 T) :
    (∫ s in 0..t,∫ x,d.coefficient (s,x)/2*(deriv (deriv f) x-deriv f x) ∂q s)=
      ∫ s in 0..t,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂q s := by
  apply intervalIntegral.integral_congr_ae_restrict
  have hsub : uIoc 0 t⊆Icc 0 T := by
    rw [uIoc_of_le ht.1]
    exact fun u hu=>⟨hu.1.le,hu.2.trans ht.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub d.equal_ae] with s hs
  exact integral_congr_ae (ae_of_all _ (fun x=>by dsimp only; rw [hs x]))

end ScalarLipschitzRepresentative

/-- Instantiation from the original weak-derivative hypotheses H1. -/
theorem original_scalar_exists_lipschitz_representative
    (T lo hi K : ℝ) (hlo : 0<lo) (hlohi : lo≤hi) (hK : 0≤K)
    (a D DD : ℝ × ℝ → ℝ) (ha : Measurable a) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ t∈Icc 0 T,∀ x,lo≤a (t,x) ∧ a (t,x)≤hi)
    (hDb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x=>a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 T),Continuous (fun x=>a (t,x))) :
    ∃ L : ℝ≥0,Nonempty (ScalarLipschitzRepresentative a T lo hi L) := by
  obtain ⟨L,_,hL⟩ := original_scalar_spatial_lipschitz T lo hi K hlo hlohi hK
    a D DD ha hD hDD hb hDb hsec hc
  exact ⟨L,scalar_exists_lipschitz_representative a ha T lo hi hlohi hb L
    (hL.mono (fun _ h=>h.1))⟩

end
end LSV
