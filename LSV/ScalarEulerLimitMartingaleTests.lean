import LSV.ScalarEulerCompensatedConsistency
import LSV.ScalarCompensatedObservationError
import LSV.ScalarEulerMartingaleTests

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
    HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
include hK hD hDD hb hsec hc

/-- The martingale residuals of the continuous interpolants vanish. The two
identities are derived from the actual Euler martingales at right grid times. -/
theorem scalarEuler_past_observations_vanish
    (μ₀ : ProbabilityMeasure ℝ) (s t : Icc (0:ℝ) d.T) (hst : s≤t)
    (F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ) (hpast : ScalarPathPast s F) :
    Tendsto (fun n=>∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)
      ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) ∧
    Tendsto (fun n=>∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
      ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop (𝓝 0) := by
  obtain ⟨C,hC,herr⟩ := d.scalarEuler_compensated_consistency hT D DD K hK hD hDD hb hsec hc
  let E := fun n=>C*((d.scalarEulerMesh n)^2+(d.scalarEulerMesh n)^4)
  let R := fun n=>Real.sqrt (Real.sqrt (E n))
  let V := d.T*d.amax
  let Q := fun n=>2*R n*Real.sqrt V+Real.sqrt (E n)+R n
  have hE (n : ℕ) : 0≤E n := by dsimp [E]; positivity
  have hE0 : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((d.scalarEulerMesh_tendsto_zero.pow 2).add
      (d.scalarEulerMesh_tendsto_zero.pow 4)).const_mul C
  have hR0 : Tendsto R atTop (𝓝 0) := by simpa [R] using hE0.sqrt.sqrt
  have hQ0 : Tendsto Q atTop (𝓝 0) := by
    simpa [Q] using (((hR0.const_mul 2).mul_const (Real.sqrt V)).add hE0.sqrt).add hR0
  have hM := d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hA := d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hQ := d.scalarPathSquareCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hbound (n : ℕ) :
      |∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)
        ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))|≤2*‖F‖*R n ∧
      |∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
        ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))|≤2*‖F‖*Q n := by
    let h := d.scalarEulerMesh n
    let j := fun v : Icc (0:ℝ) d.T=>d.scalarEulerRightIndex n v
    let poly := scalarPolygonalPath d.T (n+1) h
    let μ := (d.scalarEulerTrajectoryLaw h μ₀:Measure (ℕ → ℝ))
    have hh : 0<h := d.scalarEulerMesh_pos hT n
    have hpm : Measurable poly := scalarPolygonalPath_measurable _ _ _
    have hi (v : Icc (0:ℝ) d.T) :
        Integrable (fun z=>d.scalarPathCompensated hT.le v (poly z)) μ ∧
        Integrable (fun z=>d.scalarPathSquareCompensated hT.le v (poly z)) μ ∧
        (∫ z,|d.scalarPathCompensated hT.le v (poly z)-d.scalarEulerCompensated h (j v) z| ∂μ)≤R n ∧
        (∫ z,|d.scalarPathSquareCompensated hT.le v (poly z)-d.scalarEulerSquareCompensated h (j v) z| ∂μ)≤Q n := by
      have hV : (∫ z,(d.scalarEulerCompensated h (j v) z)^2 ∂μ)≤V := by
        apply (d.scalarEulerCompensated_second_moment h hh μ₀ (j v)).2.trans
        exact mul_le_mul_of_nonneg_right (d.scalarEulerRightTime hT n v).2.2
          (d.amin_pos.le.trans d.amin_le_amax)
      exact compensated_square_observation_error μ _ _ _ _
        ((hM v).measurable.comp hpm) (d.scalarEulerCompensated_memLp h hh μ₀ (j v))
        (d.scalarEulerCompensated_measurable h (j v)) ((hA v).measurable.comp hpm)
        (d.scalarEulerBracket_integrable h hh μ₀ (j v)) (d.scalarEulerBracket_measurable h (j v))
        (E n) V (hE n) (herr μ₀ n v).2 (herr μ₀ n v).1 hV
    have hjst : j s≤j t := Nat.ceil_mono (div_le_div_of_nonneg_right hst hh.le)
    have hz := d.scalarEuler_martingale_path_tests h hh μ₀ (n+1) (j s) (j t) hjst s
      (d.scalarEulerRightIndex_bounds hT n s).2.1 F hpast
    have hFm : Measurable (fun z=>F (poly z)) := F.continuous.measurable.comp hpm
    have hFb (z : ℕ → ℝ) : |F (poly z)|≤‖F‖ := F.norm_coe_le_norm _
    constructor
    · change |∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)
        ∂μ.map poly|≤_
      have hobs : StronglyMeasurable (fun z=>F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)) :=
        (F.continuous.mul ((hM t).sub (hM s))).stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable hpm hobs]
      exact integral_bounded_observation_error μ (fun z=>F (poly z)) _ _ _ _ hFm
        (hi s).1 (hi t).1 ((d.scalarEulerCompensated_memLp h hh μ₀ (j s)).integrable (by norm_num))
        ((d.scalarEulerCompensated_memLp h hh μ₀ (j t)).integrable (by norm_num))
        ‖F‖ (R n) (norm_nonneg _) hFb (hi s).2.2.1 (hi t).2.2.1 hz.1
    · change |∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
        ∂μ.map poly|≤_
      have hobs : StronglyMeasurable (fun z=>F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)) :=
        (F.continuous.mul ((hQ t).sub (hQ s))).stronglyMeasurable
      rw [integral_map_of_stronglyMeasurable hpm hobs]
      exact integral_bounded_observation_error μ (fun z=>F (poly z)) _ _ _ _ hFm
        (hi s).2.1 (hi t).2.1 (d.scalarEulerSquareCompensated_integrable h hh μ₀ (j s))
        (d.scalarEulerSquareCompensated_integrable h hh μ₀ (j t))
        ‖F‖ (Q n) (norm_nonneg _) hFb (hi s).2.2.2 (hi t).2.2.2 hz.2
  constructor
  · exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using (hbound n).1) (by simpa using hR0.const_mul (2*‖F‖))
  · exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using (hbound n).2) (by simpa using hQ0.const_mul (2*‖F‖))

/-- Both martingale identities under the SAME continuous-path limit law,
for every bounded continuous observable of the past. All estimates needed
for passage to the limit have been derived from the original H1 assumptions. -/
theorem scalarEuler_limit_past_martingale_identities
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P))
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) (F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ)
    (hpast : ScalarPathPast s F) :
    (∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))=0 ∧
    (∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))=0 := by
  have hz := d.scalarEuler_past_observations_vanish hT D DD K hK hD hDD hb hsec hc μ₀ s t hst F hpast
  have he := d.scalarEuler_martingale_observations_tendsto hT D DD K hK hD hDD hb hsec hc μ₀ σ P hp s t F
  exact ⟨tendsto_nhds_unique he.1 (hz.1.comp hσ.tendsto_atTop),
    tendsto_nhds_unique he.2 (hz.2.comp hσ.tendsto_atTop)⟩

end OriginalRegularity
end OriginalLSVCoefficientValues
end
end LSV
