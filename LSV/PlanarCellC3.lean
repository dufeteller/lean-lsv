import LSV.SpatialTimeAverageC3Jets
import LSV.PlanarEulerNormalizedCoefficients

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- A genuine cell average inherits the same C3 budget, independently
of the cell location and positive length. All exceptional time slices
are removed by integration, and every derivative is identified. -/
theorem planarCellAverage_contDiff_three
    (f : ℝ × (ℝ × ℝ) → ℝ) (hf : Measurable f) (K : ℝ)
    (hb : ∀ᵐs ∂(volume : Measure ℝ), ContDiff ℝ 3 (fun z => f (s,z)) ∧
      ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (fun y => f (s,y)) j) z K)
    (t h : ℝ) (hh : 0 < h) :
    ContDiff ℝ 3 (fun z => planarCellIntegral f t h z/h) ∧
      (∀j : Fin 6, ∀z, spatialTestJet (fun y => planarCellIntegral f t h y/h) j z =
        (∫s in Ioc t (t+h), spatialTestJet (fun y => f (s,y)) j z)/h) ∧
      ∀j : Fin 6, ∀z,
        fderiv ℝ (spatialTestJet (fun y => planarCellIntegral f t h y/h) j) z =
          h⁻¹ • (∫s in Ioc t (t+h), fderiv ℝ (spatialTestJet (fun y => f (s,y)) j) z) ∧
        SpatialC1BoundAt (spatialTestJet (fun y => planarCellIntegral f t h y/h) j) z K := by
  let μ : Measure ℝ := volume.restrict (Ioc t (t+h))
  have hm (z) : AEStronglyMeasurable (fun s => f (s,z)) μ :=
    (hf.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hraw := spatialIntegral_contDiff_three μ (fun s z => f (s,z)) hm K (ae_restrict_of_ae hb)
  have hmass : μ.real univ = h := by
    simp only [μ,Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,
      add_sub_cancel_left,ENNReal.toReal_ofReal hh.le]
  have he : (fun z => planarCellIntegral f t h z/h) =
      fun z => h⁻¹*(∫s, f (s,z) ∂μ) := by
    funext z
    simp only [planarCellIntegral,μ,div_eq_mul_inv,mul_comm]
  have hj (j : Fin 6) : spatialTestJet (fun z => planarCellIntegral f t h z/h) j =
      fun z => h⁻¹*spatialTestJet (fun y => ∫s, f (s,y) ∂μ) j z := by
    rw [he]
    funext z
    exact spatialTestJet_c2_const_mul h⁻¹ _ (hraw.1.of_le (by norm_num)) j z
  refine ⟨by rw [he]; exact contDiff_const.mul hraw.1, ?_, ?_⟩
  · intro j z
    rw [hj j,hraw.2.1 j]
    simp only [div_eq_mul_inv,mul_comm,μ]
  · intro j z
    have hc := (hraw.2.2 j z).2
    have hscale : |h⁻¹| * (μ.real univ*K) = K := by
      rw [hmass,abs_of_pos (inv_pos.mpr hh)]
      field_simp
    constructor
    · rw [hj j]
      change fderiv ℝ (h⁻¹ • spatialTestJet (fun y => ∫s, f (s,y) ∂μ) j) z = _
      rw [fderiv_const_smul hc.differentiable h⁻¹,(hraw.2.2 j z).1]
    · rw [hj j]
      simpa only [hscale] using hc.const_mul h⁻¹

namespace PlanarCoefficientField

/-- The actual cell-averaged drift and covariance retain the uniform
C3 budget. This follows from their original Borel fields and common
a.e. spatial bounds, not a differentiability premise on the averages. -/
theorem eulerAveragedCoefficients_uniform_C3 (d : PlanarCoefficientField) (K : ℝ)
    (hb : ∀ᵐs ∂(volume : Measure ℝ),
      (∀i : Fin 2, ContDiff ℝ 3 (fun z => d.drift i (s,z)) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (fun y => d.drift i (s,y)) j) z K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 (fun z => d.covariance i (s,z)) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (fun y => d.covariance i (s,y)) j) z K)) :
    ∀t h : ℝ, 0 < h →
      (∀i : Fin 2, ContDiff ℝ 3 (d.eulerAveragedDrift t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (d.eulerAveragedDrift t h i) j) z K) ∧
      (∀i : Fin 3, ContDiff ℝ 3 (d.eulerAveragedCovariance t h i) ∧
        ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (d.eulerAveragedCovariance t h i) j) z K) := by
  intro t h hh
  constructor
  · intro i
    have H := planarCellAverage_contDiff_three (d.drift i) (d.drift_measurable i) K
      (hb.mono (fun s hs => hs.1 i)) t h hh
    exact ⟨H.1,fun j z => (H.2.2 j z).2⟩
  · intro i
    have H := planarCellAverage_contDiff_three (d.covariance i) (d.covariance_measurable i) K
      (hb.mono (fun s hs => hs.2 i)) t h hh
    exact ⟨H.1,fun j z => (H.2.2 j z).2⟩

end PlanarCoefficientField
end
end LSV
