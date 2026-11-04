import LSV.ScalarFrozenGaussianSpatialContinuity
import LSV.GaussianSignedPicardContinuity
import Mathlib.MeasureTheory.Measure.OpenPos

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The genuine signed scalar parametrix is jointly continuous in its initial
and terminal positions at every fixed positive elapsed time. All convolution
continuity and the uniform convergence of the series have been proved. -/
theorem scalarSignedParametrix_continuous_spatial
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀u∈Icc 0 T,∀z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    Continuous (fun xy : ℝ × ℝ=>scalarSignedParametrix a ((s,t),xy)) := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ 0).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ 0).2)
  have hGc : HasSpatialContinuousKernel (scalarFrozenSignedKernel a) T := by
    intro s' t' hs' hst' ht'
    exact scalarTerminalFrozenGaussian_continuous_spatial a ha s' t' lo hi hst' hlo
      (fun u hu z=>hb u ⟨hs'.trans hu.1,hu.2.trans ht'⟩ z)
      K (fun u hu=>hK u ⟨hs'.trans hu.1,hu.2.trans ht'⟩)
  have hHc : HasSpatialContinuousKernel (scalarFrozenSignedDefect a) T := by
    intro s' t' hs' hst' ht'
    exact scalarTerminalDefect_continuous_spatial a ha s' t' lo hi hst' hlo
      (fun u hu z=>hb u ⟨hs'.trans hu.1,hu.2.trans ht'⟩ z)
      K (fun u hu=>hK u ⟨hs'.trans hu.1,hu.2.trans ht'⟩)
  exact signedPicardKernel_continuous_spatial _ _
    (scalarTerminalFrozenGaussian_joint_measurable a ha) (scalarTerminalDefect_joint_measurable a ha)
    T (4*hi) (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K)
    (by positivity) (scalarFrozenLeadingBudget_nonneg lo hi T) (scalarFrozenDefectBudget_nonneg lo hi T K)
    (scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb)
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK) hGc hHc s t hs hst ht

theorem scalarSignedParametrix_tendstoUniformly_spatial
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀u∈Icc 0 T,∀z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T) :
    TendstoUniformly
      (fun N (xy : ℝ × ℝ)=>∑n∈Finset.range N,signedParabolicPicard
        (scalarFrozenSignedKernel a) (scalarFrozenSignedDefect a) n ((s,t),xy))
      (fun xy=>scalarSignedParametrix a ((s,t),xy)) atTop := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ 0).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ 0).2)
  exact signedPicardKernel_tendstoUniformly_spatial _ _
    (scalarTerminalFrozenGaussian_joint_measurable a ha) (scalarTerminalDefect_joint_measurable a ha)
    T (4*hi) (scalarFrozenLeadingBudget lo hi T) (scalarFrozenDefectBudget lo hi T K)
    (by positivity) (scalarFrozenLeadingBudget_nonneg lo hi T) (scalarFrozenDefectBudget_nonneg lo hi T K)
    (scalarFrozenSignedKernel_gaussian_bound a ha lo hi T hlo hb)
    (scalarFrozenSignedDefect_gaussian_bound a ha lo hi T hlo hb K hK) s t hs hst ht

/-- Once the separate law-identification argument has supplied nonnegativity
almost everywhere in the terminal variable, proved continuity removes that
exceptional set. The measure-identification premise is not claimed here. -/
theorem scalarSignedParametrix_nonnegative_of_ae
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀u∈Icc 0 T,∀z,lo≤a (u,z) ∧ a (u,z)≤hi)
    (K : ℝ≥0) (hK : ∀u∈Icc 0 T,LipschitzWith K (fun z=>a (u,z)))
    (s t x : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (hnonneg : ∀ᵐ y ∂volume,0≤scalarSignedParametrix a ((s,t),(x,y))) :
    ∀y,0≤scalarSignedParametrix a ((s,t),(x,y)) := by
  have hc : Continuous (fun y : ℝ=>scalarSignedParametrix a ((s,t),(x,y))) :=
    (scalarSignedParametrix_continuous_spatial a ha lo hi T hlo hb K hK s t hs hst ht).comp
    (continuous_const.prodMk continuous_id)
  have hd := (volume : Measure ℝ).dense_of_ae hnonneg
  have hclosed : IsClosed {y : ℝ|0≤scalarSignedParametrix a ((s,t),(x,y))} :=
    isClosed_le continuous_const hc
  intro y
  apply hclosed.closure_subset
  rw [hd.closure_eq]
  exact mem_univ y

end
end LSV
