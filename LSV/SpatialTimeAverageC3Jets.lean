import LSV.SpatialTimeAverageC3

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

theorem spatialTestJet_time_aestronglyMeasurable
    (μ : Measure ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (hr : ∀ᵐt ∂μ, ContDiff ℝ 3 (f t)) (j : Fin 6) (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun t => spatialTestJet (f t) j z) μ := by
  have hd := hr.mono (fun t ht => ht.differentiable (by norm_num))
  have hx (z) := spatialDirectionalPartial_time_aestronglyMeasurable μ f hm hd (1,0) z
  have hy (z) := spatialDirectionalPartial_time_aestronglyMeasurable μ f hm hd (0,1) z
  have hdx := hr.mono (fun t ht =>
    (spatialTestJet_contDiff_one_of_contDiff_three (f t) ht 1).differentiable (by norm_num))
  have hdy := hr.mono (fun t ht =>
    (spatialTestJet_contDiff_one_of_contDiff_three (f t) ht 2).differentiable (by norm_num))
  fin_cases j
  · exact hm z
  · exact hx z
  · exact hy z
  · exact spatialDirectionalPartial_time_aestronglyMeasurable μ
      (fun t => spatialTestJet (f t) 1) hx hdx (1,0) z
  · exact spatialDirectionalPartial_time_aestronglyMeasurable μ
      (fun t => spatialTestJet (f t) 1) hx hdx (0,1) z
  · exact spatialDirectionalPartial_time_aestronglyMeasurable μ
      (fun t => spatialTestJet (f t) 2) hy hdy (0,1) z

theorem spatialTestJet_fderiv_time_aestronglyMeasurable
    (μ : Measure ℝ) (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (hr : ∀ᵐt ∂μ, ContDiff ℝ 3 (f t)) (j : Fin 6) (z : ℝ × ℝ) :
    AEStronglyMeasurable (fun t => fderiv ℝ (spatialTestJet (f t) j) z) μ :=
  spatialFDeriv_time_aestronglyMeasurable μ (fun t => spatialTestJet (f t) j)
    (spatialTestJet_time_aestronglyMeasurable μ f hm hr j)
    (hr.mono (fun t ht =>
      (spatialTestJet_contDiff_one_of_contDiff_three (f t) ht j).differentiable (by norm_num))) z

theorem spatialIntegral_directional_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (B : ℝ) (hb : ∀ᵐt ∂μ, ContDiff ℝ 1 (f t) ∧
      ∀z, ‖f t z‖ ≤ B ∧ ‖fderiv ℝ (f t) z‖ ≤ B) (v z : ℝ × ℝ) :
    spatialDirectionalPartial v (fun y => ∫t, f t y ∂μ) z =
      ∫t, spatialDirectionalPartial v (f t) z ∂μ := by
  have hd := hb.mono (fun t ht => ht.1.differentiable (by norm_num))
  have hi : Integrable (fun t => fderiv ℝ (f t) z) μ :=
    (integrable_const B).mono' (spatialFDeriv_time_aestronglyMeasurable μ f hm hd z)
      (hb.mono (fun t ht => (ht.2 z).2))
  unfold spatialDirectionalPartial
  rw [(spatialIntegral_contDiff_one μ f hm B hb).2 z |>.1,
    ContinuousLinearMap.integral_apply hi]

/-- All six genuine jets commute with finite time integration; their
first derivatives commute as well. This constructs C3 regularity of
the average from the a.e. C3 slices, without choosing values at grid times. -/
theorem spatialIntegral_contDiff_three (μ : Measure ℝ) [IsFiniteMeasure μ]
    (f : ℝ → ℝ × ℝ → ℝ)
    (hm : ∀z, AEStronglyMeasurable (fun t => f t z) μ)
    (K : ℝ) (hb : ∀ᵐt ∂μ, ContDiff ℝ 3 (f t) ∧
      ∀j : Fin 6, ∀z, SpatialC1BoundAt (spatialTestJet (f t) j) z K) :
    ContDiff ℝ 3 (fun z => ∫t, f t z ∂μ) ∧
      (∀j : Fin 6, spatialTestJet (fun z => ∫t, f t z ∂μ) j =
        fun z => ∫t, spatialTestJet (f t) j z ∂μ) ∧
      ∀j : Fin 6, ∀z,
        fderiv ℝ (spatialTestJet (fun y => ∫t, f t y ∂μ) j) z =
          (∫t, fderiv ℝ (spatialTestJet (f t) j) z ∂μ) ∧
        SpatialC1BoundAt (spatialTestJet (fun y => ∫t, f t y ∂μ) j) z (μ.real univ*K) := by
  have hr := hb.mono (fun t ht => ht.1)
  have hjm (j : Fin 6) := spatialTestJet_time_aestronglyMeasurable μ f hm hr j
  have hjb (j : Fin 6) : ∀ᵐt ∂μ, ContDiff ℝ 1 (spatialTestJet (f t) j) ∧
      ∀z, ‖spatialTestJet (f t) j z‖ ≤ K ∧ ‖fderiv ℝ (spatialTestJet (f t) j) z‖ ≤ K :=
    hb.mono (fun t ht => ⟨spatialTestJet_contDiff_one_of_contDiff_three _ ht.1 j,
      fun z => ⟨(ht.2 j z).value_bound,(ht.2 j z).derivative_bound⟩⟩)
  have hh (j : Fin 6) := spatialIntegral_contDiff_one μ (fun t => spatialTestJet (f t) j)
    (hjm j) K (hjb j)
  have hx : partialX (fun z => ∫t, f t z ∂μ) = fun z => ∫t, partialX (f t) z ∂μ := by
    funext z
    exact spatialIntegral_directional_eq μ f hm K (hjb 0) (1,0) z
  have hy : partialY (fun z => ∫t, f t z ∂μ) = fun z => ∫t, partialY (f t) z ∂μ := by
    funext z
    exact spatialIntegral_directional_eq μ f hm K (hjb 0) (0,1) z
  have he (j : Fin 6) : spatialTestJet (fun z => ∫t, f t z ∂μ) j =
      fun z => ∫t, spatialTestJet (f t) j z ∂μ := by
    fin_cases j
    · rfl
    · exact hx
    · exact hy
    · change partialX (partialX (fun z => ∫t, f t z ∂μ)) = _
      rw [hx]
      funext z
      exact spatialIntegral_directional_eq μ (fun t => spatialTestJet (f t) 1)
        (hjm 1) K (hjb 1) (1,0) z
    · change partialY (partialX (fun z => ∫t, f t z ∂μ)) = _
      rw [hx]
      funext z
      exact spatialIntegral_directional_eq μ (fun t => spatialTestJet (f t) 1)
        (hjm 1) K (hjb 1) (0,1) z
    · change partialY (partialY (fun z => ∫t, f t z ∂μ)) = _
      rw [hy]
      funext z
      exact spatialIntegral_directional_eq μ (fun t => spatialTestJet (f t) 2)
        (hjm 2) K (hjb 2) (0,1) z
  refine ⟨spatial_contDiff_three_of_jets _ (fun j => ?_),he,?_⟩
  · rw [he j]
    exact (hh j).1
  · intro j z
    rw [he j]
    exact (hh j).2 z

end
end LSV
