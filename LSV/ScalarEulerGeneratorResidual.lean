import LSV.ScalarGeneratorActionConsistency

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem scalarEulerFrozenAction_integrable (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hgB : ∀ x,|g x|≤B)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (d.scalarEulerFrozenAction g h n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  apply Integrable.mono' (integrable_const (((n:ℝ)*h)*d.amax*B/2))
    (d.scalarEulerFrozenAction_measurable g hg h n).aestronglyMeasurable
  exact ae_of_all _ (d.scalarEulerFrozenAction_bound g B hgB h hh n)

theorem scalarEulerFrozenAction_integral (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hgB : ∀ x,|g x|≤B)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    (∫ z,d.scalarEulerFrozenAction g h n z
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=
      ∑ k∈Finset.range n,∫ x,(h*d.scalarEulerVariance ((k:ℝ)*h) h x)/2*g x
        ∂(d.scalarEulerLaw h μ₀ k : Measure ℝ) := by
  let P := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hf (k : ℕ) : Measurable (fun x=>(h*d.scalarEulerVariance ((k:ℝ)*h) h x)/2*g x) := by
    have hv := d.scalarEulerVariance_measurable ((k:ℝ)*h) h
    fun_prop
  have hi (k : ℕ) : Integrable (fun z : ℕ → ℝ=>(h*d.scalarEulerVariance ((k:ℝ)*h) h (z k))/2*g (z k)) P := by
    apply Integrable.mono' (integrable_const (h*d.amax/2*B))
      ((hf k).comp (measurable_pi_apply k)).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      dsimp only [Function.comp_def]
      rw [Real.norm_eq_abs,abs_mul]
      have hv := d.scalarEulerVariance_bounds ((k:ℝ)*h) h hh (z k)
      have hv0 := d.amin_pos.le.trans hv.1
      rw [abs_of_nonneg (by positivity : 0≤h*d.scalarEulerVariance ((k:ℝ)*h) h (z k)/2)]
      exact mul_le_mul (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hv.2 hh.le) (by norm_num)) (hgB _) (abs_nonneg _) (by positivity))
  unfold scalarEulerFrozenAction
  rw [integral_finsetSum _ (fun k _=>hi k)]
  apply Finset.sum_congr rfl
  intro k hk
  change _=∫ x,(h*d.scalarEulerVariance ((k:ℝ)*h) h x)/2*g x ∂P.map (fun z=>z k)
  rw [integral_map_of_stronglyMeasurable (measurable_pi_apply k) (hf k).stronglyMeasurable]

/-- The Euler weak equation written on the actual trajectory probability. -/
theorem scalarEuler_discrete_generator_residual_bound (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (hT : h≤d.T) (μ₀ : ProbabilityMeasure ℝ)
    (n : ℕ) (hnT : (n:ℝ)*h≤d.T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₀ B₂ B₃ Bg : ℝ)
    (hB₀ : ∀ x,|φ x|≤B₀) (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃)
    (hgB : ∀ x,|iteratedDeriv 2 φ x-deriv φ x|≤Bg) :
    |∫ z,φ (z n)-φ (z 0)-d.scalarEulerFrozenAction
        (fun x=>iteratedDeriv 2 φ x-deriv φ x) h n z
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))|≤
      d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt h+B₂*d.amax^2*h/8) := by
  let P := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
  let g := fun x=>iteratedDeriv 2 φ x-deriv φ x
  have hd1 : Continuous (deriv φ) := by
    simpa using (ContDiff.continuous_iteratedDeriv 1 hφ (by norm_num))
  have hgc : Continuous g := (ContDiff.continuous_iteratedDeriv 2 hφ (by norm_num)).sub hd1
  have hφm := hφ.continuous.measurable
  have hi (k : ℕ) : Integrable (fun z : ℕ → ℝ=>φ (z k)) P := by
    apply Integrable.mono' (integrable_const B₀)
      (hφm.comp (measurable_pi_apply k)).aestronglyMeasurable
    exact ae_of_all _ (fun z=>hB₀ (z k))
  have he (k : ℕ) : (∫ z,φ (z k) ∂P)=∫ x,φ x ∂(d.scalarEulerLaw h μ₀ k : Measure ℝ) := by
    change _=∫ x,φ x ∂P.map (fun z=>z k)
    rw [integral_map_of_stronglyMeasurable (measurable_pi_apply k) hφ.continuous.stronglyMeasurable]
  have hiφ : Integrable (fun z : ℕ → ℝ=>φ (z n)-φ (z 0)) P := (hi n).sub (hi 0)
  rw [integral_sub hiφ (d.scalarEulerFrozenAction_integrable g hgc.measurable Bg hgB h hh μ₀ n),
    integral_sub (hi n) (hi 0),he n,he 0,d.scalarEulerLaw_zero,
    d.scalarEulerFrozenAction_integral g hgc.measurable Bg hgB h hh μ₀ n]
  exact d.scalarEulerLaw_generator_sum h hh hT μ₀ n hnT φ hφ B₀ B₂ B₃ hB₀ hB₂ hB₃

/-- Moving a bounded Lipschitz test from its right Euler endpoint back to t
has a vanishing expectation error, proved from the constructed increment law. -/
theorem scalarEuler_test_value_error (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) (t : Icc (0:ℝ) d.T)
    (φ : ℝ → ℝ) (Kφ : ℝ≥0) (hφ : LipschitzWith Kφ φ) (B : ℝ) (hB : ∀ x,|φ x|≤B) :
    (∫ z,|φ (scalarPolygonalPath d.T (n+1) (d.scalarEulerMesh n) z t)-
        φ (z (d.scalarEulerRightIndex n t))|
      ∂(d.scalarEulerTrajectoryLaw (d.scalarEulerMesh n) μ₀ : Measure (ℕ → ℝ)))≤
      (Kφ:ℝ)*Real.sqrt (Real.sqrt
        (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*(d.scalarEulerMesh n)^2)) := by
  let h := d.scalarEulerMesh n
  let j := d.scalarEulerRightIndex n t
  let u := d.scalarEulerRightTime hT n t
  let poly := scalarPolygonalPath d.T (n+1) h
  let μ := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
  let X := fun z : ℕ → ℝ=>poly z t-poly z u
  let C := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*h^2
  have hh := d.scalarEulerMesh_pos hT n
  have hj := (d.scalarEulerRightIndex_bounds hT n t).1
  have htu := (d.scalarEulerRightIndex_bounds hT n t).2.1
  have hut := (d.scalarEulerRightTime_error hT n t).2
  have hpm := scalarPolygonalPath_measurable d.T (n+1) h
  have hjz (z : ℕ → ℝ) : poly z u=z j := scalarPolygonal_grid (n+1) j hj h hh.ne' z
  have hx4 : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C := by
    have hb := d.scalarEuler_polygonal_fourth_moment (n+1) h hh μ₀ t u t.2.1 htu
      (u.2.2.trans_eq (d.scalarEulerMesh_covers n).symm) u.2.2
    have he (z : ℕ → ℝ) : (X z)^4=(scalarPolygonal (n+1) h z u-scalarPolygonal (n+1) h z t)^4 := by
      dsimp [X,poly,scalarPolygonalPath]; ring
    simp_rw [he]
    apply hb.trans (ENNReal.ofReal_le_ofReal _)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr htu) hut 2) (by positivity)
  have hXm : Measurable X := by
    exact ((ContinuousMap.measurable_eval t).comp hpm).sub ((ContinuousMap.measurable_eval u).comp hpm)
  have hx := fourth_error_lower_moments μ X hXm C (by dsimp [C]; positivity) hx4
  have hiX := (hx.1.integrable (by norm_num)).abs
  have hφm := hφ.continuous.measurable
  have hiφ (s : Icc (0:ℝ) d.T) : Integrable (fun z=>φ (poly z s)) μ := by
    apply Integrable.mono' (integrable_const B)
      (hφm.comp ((ContinuousMap.measurable_eval s).comp hpm)).aestronglyMeasurable
    exact ae_of_all _ (fun z=>hB _)
  have hp (z : ℕ → ℝ) : |φ (poly z t)-φ (poly z u)|≤(Kφ:ℝ)*|X z| := by
    exact hφ.dist_le_mul _ _
  have he := integral_mono_ae ((hiφ t).sub (hiφ u) |>.abs) (hiX.const_mul (Kφ:ℝ)) (ae_of_all _ hp)
  rw [integral_const_mul] at he
  simp_rw [hjz] at he
  exact he.trans (mul_le_mul_of_nonneg_left hx.2.2 Kφ.coe_nonneg)

end OriginalLSVCoefficientValues
end
end LSV
