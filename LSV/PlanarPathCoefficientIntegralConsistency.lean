import LSV.PlanarPathCoefficientIntegralFrozen
import LSV.PlanarEulerVariationBudget
import LSV.PlanarEulerGridTimes

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace PlanarCoefficientField
variable (d : PlanarCoefficientField) (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
include hε hK hbd hbc hell

/-- Fourth-moment consistency of the genuine cell-frozen coefficient
primitive, at every covered grid endpoint and under the same Euler law. -/
theorem euler_frozen_coefficient_fourth
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c)
    (B : ℝ) (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (L : ℝ≥0) (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (N n : ℕ) (hn : n≤N) (h : ℝ) (hh : 0<h) (hnT : (n:ℝ)*h≤T) :
    (∫⁻z,ENNReal.ofReal (((∫s in Ioc 0 ((n:ℝ)*h),c (s,planarPolygonalReal N h z s))-
      planarFrozenCoefficientSum c h n z)^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
        ENNReal.ofReal ((L:ℝ)^4*(2*(48*Real.exp (K*(Real.sqrt T+1/2))))*((n:ℝ)*h)^4*h^2) := by
  have he (z : ℕ→ℝ×ℝ) :
      ((∫s in Ioc 0 ((n:ℝ)*h),c (s,planarPolygonalReal N h z s))-
        planarFrozenCoefficientSum c h n z)^4≤
        (L:ℝ)^4*(h*(∑k∈Finset.range n,‖z (k+1)-z k‖))^4 := by
    have hp:=pow_le_pow_left₀ (abs_nonneg _)
      (planarPolygonal_coefficient_error c hc B hb L hL N n hn h hh z) 4
    rw [←abs_pow,abs_of_nonneg (show 0≤((_ : ℝ))^4 by positivity)] at hp
    exact hp.trans_eq (by ring)
  calc _≤(∫⁻z,ENNReal.ofReal ((L:ℝ)^4*(h*(∑k∈Finset.range n,‖z (k+1)-z k‖))^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))) :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _=ENNReal.ofReal ((L:ℝ)^4)*(∫⁻z,ENNReal.ofReal ((h*(∑k∈Finset.range n,‖z (k+1)-z k‖))^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))) := by
        simp_rw [ENNReal.ofReal_mul (by positivity : 0≤(L:ℝ)^4)]
        rw [lintegral_const_mul _ (by fun_prop)]
    _≤ENNReal.ofReal ((L:ℝ)^4)*
        ENNReal.ofReal (2*(48*Real.exp (K*(Real.sqrt T+1/2)))*((n:ℝ)*h)^4*h^2) :=
          mul_le_mul' le_rfl (d.euler_grid_variation_fourth ε K T hε hK hbd hbc hell h hh μ₀ n hnT)
    _=_:=by rw [←ENNReal.ofReal_mul (by positivity : 0≤(L:ℝ)^4)]; congr 1; ring

/-- Off-grid consistency, at the right endpoint needed for nonanticipating
martingale observations. The error tends to zero uniformly in t, with no
moment of the initial position and no time regularity of the coefficients. -/
theorem euler_path_coefficient_consistency
    (hT : 0<T) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ) (hB : 0≤B)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (L : ℝ≥0) (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (n : ℕ) (t : Icc (0:ℝ) T) :
    (∫⁻z,ENNReal.ofReal ((planarPathCoefficientIntegral c T hT.le t
        (planarPolygonalPath T (n+1) (planarEulerMesh T n) z)-
        planarFrozenCoefficientSum c (planarEulerMesh T n) (planarEulerRightIndex T n t) z)^4)
      ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal ((8*(B^4+(L:ℝ)^4*(2*(48*Real.exp (K*(Real.sqrt T+1/2))))*T^4))*
        ((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)) := by
  let h:=planarEulerMesh T n
  let j:=planarEulerRightIndex T n t
  let u:=planarEulerRightTime T hT n t
  let poly:=planarPolygonalPath T (n+1) h
  let μ:Measure (ℕ→ℝ×ℝ):=(d.eulerTrajectoryLaw h μ₀ : Measure _)
  let D:=(L:ℝ)^4*(2*(48*Real.exp (K*(Real.sqrt T+1/2))))*T^4
  have hD:0≤D:=by dsimp [D]; positivity
  have hh:0<h:=planarEulerMesh_pos T hT n
  have hj:j≤n+1:=(planarEulerRightIndex_bounds T hT n t).1
  have htu:t.1≤u.1:=(planarEulerRightIndex_bounds T hT n t).2.1
  have hut:u.1-t.1≤h:=(planarEulerRightTime_error T hT n t).2
  have him (v:Icc (0:ℝ) T):Measurable (fun z=>planarPathCoefficientIntegral c T hT.le v (poly z)):=
    (planarPathCoefficientIntegral_continuous c hc B hb L hL T hT.le v v.property.1).measurable.comp
      (planarPolygonalPath_continuous T (n+1) h).measurable
  have hsmall : (∫⁻z,ENNReal.ofReal ((planarPathCoefficientIntegral c T hT.le t (poly z)-
      planarPathCoefficientIntegral c T hT.le u (poly z))^4) ∂μ)≤ENNReal.ofReal (B^4*h^4) := by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal (B^4*h^4)) _).trans_eq (by simp [μ])
    intro z
    apply ENNReal.ofReal_le_ofReal
    have he:=planarPathCoefficientIntegral_time_bound c hc B hb T hT.le u t u.property.1 t.property.1 (poly z)
    rw [abs_sub_comm t.1 u.1,abs_of_nonneg (sub_nonneg.mpr htu)] at he
    have hp:=pow_le_pow_left₀ (abs_nonneg _)
      (he.trans (mul_le_mul_of_nonneg_left hut hB)) 4
    rw [←abs_pow,abs_of_nonneg (show 0≤((_ : ℝ))^4 by positivity)] at hp
    exact hp.trans_eq (by ring)
  have hgrid : (∫⁻z,ENNReal.ofReal ((planarPathCoefficientIntegral c T hT.le u (poly z)-
      planarFrozenCoefficientSum c h j z)^4) ∂μ)≤ENNReal.ofReal (D*h^2) := by
    dsimp only [poly]
    simp_rw [planarPathCoefficientIntegral_polygonal c T hT.le (n+1) h u]
    have he:=d.euler_frozen_coefficient_fourth ε K T hε hK hbd hbc hell μ₀ c hc B hb L hL
      (n+1) j hj h hh u.property.2
    apply he.trans (ENNReal.ofReal_le_ofReal _)
    dsimp [D]
    gcongr
    exact u.property.2
  have he:=lintegral_fourth_add_bound μ _ _ ((him t).sub (him u))
    ((him u).sub (planarFrozenCoefficientSum_measurable c hc h j))
    (B^4*h^4) (D*h^2) (by positivity) (by positivity) hsmall hgrid
  change (∫⁻z,ENNReal.ofReal (((planarPathCoefficientIntegral c T hT.le t (poly z)-
    planarPathCoefficientIntegral c T hT.le u (poly z))+
    (planarPathCoefficientIntegral c T hT.le u (poly z)-planarFrozenCoefficientSum c h j z))^4) ∂μ)≤_ at he
  simp only [sub_add_sub_cancel] at he
  apply he.trans (ENNReal.ofReal_le_ofReal _)
  change 8*(B^4*h^4+D*h^2)≤8*(B^4+D)*(h^2+h^4)
  nlinarith [mul_nonneg hD (show 0≤h^4 by positivity),
    mul_nonneg (show 0≤B^4 by positivity) (sq_nonneg h)]

/-- The same estimate closes the error for arbitrary time choices on the
refining meshes, and hence for fixed observation times as a special case. -/
theorem euler_path_coefficient_error_tendsto
    (hT : 0<T) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ) (hB : 0≤B)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (L : ℝ≥0) (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (t : ℕ→Icc (0:ℝ) T) :
    Tendsto (fun n=>∫⁻z,ENNReal.ofReal ((planarPathCoefficientIntegral c T hT.le (t n)
        (planarPolygonalPath T (n+1) (planarEulerMesh T n) z)-
        planarFrozenCoefficientSum c (planarEulerMesh T n) (planarEulerRightIndex T n (t n)) z)^4)
      ∂(d.eulerTrajectoryLaw (planarEulerMesh T n) μ₀ : Measure (ℕ→ℝ×ℝ))) atTop (𝓝 0) := by
  let C:=8*(B^4+(L:ℝ)^4*(2*(48*Real.exp (K*(Real.sqrt T+1/2))))*T^4)
  have he : Tendsto (fun n=>C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)) atTop (𝓝 0) := by
    simpa using (((planarEulerMesh_tendsto_zero T).pow 2).add
      ((planarEulerMesh_tendsto_zero T).pow 4)).const_mul C
  have hE : Tendsto (fun n=>ENNReal.ofReal (C*((planarEulerMesh T n)^2+(planarEulerMesh T n)^4)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun _=>bot_le)
  intro n
  exact d.euler_path_coefficient_consistency ε K T hε hK hbd hbc hell hT μ₀ c hc B hB hb L hL n (t n)

end PlanarCoefficientField
end
end LSV
