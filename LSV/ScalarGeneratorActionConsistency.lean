import LSV.ScalarEulerMarginalGenerator
import LSV.ScalarPathBracketTime
import LSV.ScalarEulerGridTimes
import LSV.ScalarMomentErrorBounds

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem bounded_product_lipschitz (f g : ℝ → ℝ) (A B : ℝ)
    (hfB : ∀ x,|f x|≤A) (hgB : ∀ x,|g x|≤B)
    (Kf Kg : ℝ≥0) (hf : LipschitzWith Kf f) (hg : LipschitzWith Kg g) :
    LipschitzWith ⟨(Kf:ℝ)*B+A*(Kg:ℝ),by
      have hA := (abs_nonneg _).trans (hfB 0)
      have hB := (abs_nonneg _).trans (hgB 0)
      positivity⟩ (fun x=>f x*g x) := by
  have hA := (abs_nonneg _).trans (hfB 0)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hf' := hf.dist_le_mul x y
  have hg' := hg.dist_le_mul x y
  simp only [Real.dist_eq] at hf' hg' ⊢
  have he : f x*g x-f y*g y=(f x-f y)*g x+f y*(g x-g y) := by ring
  rw [he]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have h1 := mul_le_mul hf' (hgB x) (abs_nonneg _) (by positivity)
  have h2 := mul_le_mul (hfB y) hg' (abs_nonneg _) hA
  change _≤((Kf:ℝ)*B+A*(Kg:ℝ))*|x-y|
  nlinarith

theorem scalarPathAction_time_bound (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (g : ℝ → ℝ) (hg : Measurable g) (A B : ℝ)
    (haB : ∀ sx,|a sx|≤A) (hgB : ∀ x,|g x|≤B)
    (T : ℝ) (hT : 0≤T) (s t : Icc (0:ℝ) T) (z : C(Icc (0:ℝ) T,ℝ)) :
    |scalarPathAction a g T hT t z-scalarPathAction a g T hT s z|
      ≤(A*B/2)*|t.1-s.1| := by
  have hA := (abs_nonneg _).trans (haB (0,0))
  have hz : Measurable (fun u=>z (scalarTimeClamp T hT u)) := by fun_prop
  have hm : Measurable (fun u=>a (u,z (scalarTimeClamp T hT u))*g (z (scalarTimeClamp T hT u))) :=
    (ha.comp (measurable_id.prodMk hz)).mul (hg.comp hz)
  have hb (u : ℝ) : |a (u,z (scalarTimeClamp T hT u))*g (z (scalarTimeClamp T hT u))|≤A*B := by
    rw [abs_mul]
    exact mul_le_mul (haB _) (hgB _) (abs_nonneg _) hA
  have he := bounded_primitive_time_bound _ hm (A*B) hb s t s.2.1 t.2.1
  simp only [scalarPathAction,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  nlinarith

theorem scalarPathAction_polygonal (a : ℝ × ℝ → ℝ) (g : ℝ → ℝ)
    (T : ℝ) (hT : 0≤T) (N : ℕ) (h : ℝ) (t : Icc (0:ℝ) T) (z : ℕ → ℝ) :
    scalarPathAction a g T hT t (scalarPolygonalPath T N h z)=
      (1/2:ℝ)*∫ s in Ioc 0 t.1,a (s,scalarPolygonal N h z s)*g (scalarPolygonal N h z s) := by
  unfold scalarPathAction
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT : s∈Icc 0 T := ⟨hs.1.le,hs.2.trans t.2.2⟩
  change a (s,scalarPolygonal N h z (scalarTimeClamp T hT s).1)*
    g (scalarPolygonal N h z (scalarTimeClamp T hT s).1)=_
  rw [scalarTimeClamp_value T hT s hsT]

namespace OriginalLSVCoefficientValues

def scalarEulerFrozenAction (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (h : ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k∈Finset.range n,(h*d.scalarEulerVariance ((k:ℝ)*h) h (z k))/2*g (z k)

theorem scalarEulerFrozenAction_measurable (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (hg : Measurable g) (h : ℝ) (n : ℕ) :
    Measurable (d.scalarEulerFrozenAction g h n) := by
  unfold scalarEulerFrozenAction
  apply Finset.measurable_sum
  intro k hk
  have hv := d.scalarEulerVariance_measurable ((k:ℝ)*h) h
  fun_prop

theorem scalarEulerFrozenAction_bound (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (B : ℝ) (hgB : ∀ x,|g x|≤B)
    (h : ℝ) (hh : 0<h) (n : ℕ) (z : ℕ → ℝ) :
    |d.scalarEulerFrozenAction g h n z|≤((n:ℝ)*h)*d.amax*B/2 := by
  have hB := (abs_nonneg _).trans (hgB 0)
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  unfold scalarEulerFrozenAction
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑ k∈Finset.range n,|(h*d.scalarEulerVariance ((k:ℝ)*h) h (z k))/2*g (z k)|)
      ≤∑ _k∈Finset.range n,h*d.amax*B/2 := by
        apply Finset.sum_le_sum
        intro k hk
        have hv := d.scalarEulerVariance_bounds ((k:ℝ)*h) h hh (z k)
        have hv0 := d.amin_pos.le.trans hv.1
        rw [abs_mul,abs_of_nonneg (by positivity : 0≤h*d.scalarEulerVariance ((k:ℝ)*h) h (z k)/2)]
        calc _ ≤ (h*d.amax/2)*B :=
              mul_le_mul
                (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv.2 hh.le) (by norm_num))
                (hgB _) (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = _ := by simp; ring

theorem scalarEulerFrozenAction_integrated (d : OriginalLSVCoefficientValues)
    (g : ℝ → ℝ) (h : ℝ) (hh : 0<h) (n : ℕ) (z : ℕ → ℝ) :
    d.scalarEulerFrozenAction g h n z=(1/2:ℝ)*
      ∑ k∈Finset.range n,∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),
        extendedFactorDiffusion d.T d.amin d.a (s,z k)*g (z k) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show ((k:ℝ)+1)*h=(k:ℝ)*h+h by ring,integral_mul_const]
  change h*scalarTimeAverage _ ((k:ℝ)*h) h (z k)/2*g (z k)=_
  rw [scalarTimeAverage_mul _ _ _ _ hh.ne']
  ring

/-- The action of the original generator on the polygonal path agrees in L1
with the cell-frozen action. Its explicit budget vanishes as the mesh tends to
zero. No time continuity and no moment of the initial coordinate are used. -/
theorem scalarEuler_generator_action_consistency (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (L : ℝ≥0)
    (hL : ∀ᵐ s ∂volume,LipschitzWith L (fun x=>extendedFactorDiffusion d.T d.amin d.a (s,x)))
    (g : ℝ → ℝ) (B : ℝ) (Kg : ℝ≥0) (hgB : ∀ x,|g x|≤B) (hg : LipschitzWith Kg g)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) (t : Icc (0:ℝ) d.T)
    (hAc : ∀ u : Icc (0:ℝ) d.T,Continuous
      (scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT.le u)) :
    (∫ z,|scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) g d.T hT.le t
        (scalarPolygonalPath d.T (n+1) (d.scalarEulerMesh n) z)-
      d.scalarEulerFrozenAction g (d.scalarEulerMesh n) (d.scalarEulerRightIndex n t) z|
      ∂(d.scalarEulerTrajectoryLaw (d.scalarEulerMesh n) μ₀ : Measure (ℕ → ℝ)))≤
      (d.amax*B/2)*d.scalarEulerMesh n+((L:ℝ)*B+d.amax*(Kg:ℝ))/2*
        Real.sqrt (Real.sqrt (48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*
          d.T^4*(d.scalarEulerMesh n)^2)) := by
  let a := extendedFactorDiffusion d.T d.amin d.a
  have ha : Measurable a := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have haB : ∀ sx,|a sx|≤d.amax := by
    intro sx
    have he := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  have hB := (abs_nonneg _).trans (hgB 0)
  have hgm := hg.continuous.measurable
  let Lp : ℝ≥0 := ⟨(L:ℝ)*B+d.amax*(Kg:ℝ),by positivity⟩
  have hprodB (sx : ℝ × ℝ) : |a sx*g sx.2|≤d.amax*B := by
    rw [abs_mul]; exact mul_le_mul (haB sx) (hgB sx.2) (abs_nonneg _) hA
  have hprodL : ∀ᵐ s ∂volume,LipschitzWith Lp (fun x=>a (s,x)*g x) := by
    filter_upwards [hL] with s hs
    exact bounded_product_lipschitz _ g d.amax B (fun x=>haB (s,x)) hgB L Kg hs hg
  let h := d.scalarEulerMesh n
  let j := d.scalarEulerRightIndex n t
  let u := d.scalarEulerRightTime hT n t
  let poly := scalarPolygonalPath d.T (n+1) h
  let μ := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
  let X : (ℕ → ℝ) → ℝ := fun z=>h*(∑ k∈Finset.range j,|z (k+1)-z k|)
  let C := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*d.T^4*h^2
  have hh : 0<h := d.scalarEulerMesh_pos hT n
  have hj := (d.scalarEulerRightIndex_bounds hT n t).1
  have hju : (j:ℝ)*h≤d.T := u.2.2
  have hx4 : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C := by
    apply (d.scalarEuler_bracket_error_budget h hh μ₀ j hju).trans
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    gcongr
  have hx := fourth_error_lower_moments μ X (by dsimp [X]; fun_prop) C (by dsimp [C]; positivity) hx4
  have hXi : Integrable X μ := hx.1.integrable (by norm_num)
  have hXnonneg (z : ℕ → ℝ) : 0≤X z := by dsimp [X]; positivity
  have hXbound : (∫ z,X z ∂μ)≤Real.sqrt (Real.sqrt C) := by
    simpa only [abs_of_nonneg (hXnonneg _)] using hx.2.2
  have hpm : Measurable poly := scalarPolygonalPath_measurable _ _ _
  have hAm (s : Icc (0:ℝ) d.T) : Measurable (fun z=>scalarPathAction a g d.T hT.le s (poly z)) :=
    (hAc s).measurable.comp hpm
  have hAi : Integrable (fun z=>scalarPathAction a g d.T hT.le t (poly z)) μ := by
    apply Integrable.mono' (integrable_const (t.1*d.amax*B/2)) (hAm t).aestronglyMeasurable
    exact ae_of_all _ (fun z=>scalarPathAction_bound a g d.amax B haB hgB d.T hT.le t t.2.1 (poly z))
  have hFi : Integrable (d.scalarEulerFrozenAction g h j) μ := by
    apply Integrable.mono' (integrable_const (((j:ℝ)*h)*d.amax*B/2))
      (d.scalarEulerFrozenAction_measurable g hg.continuous.measurable h j).aestronglyMeasurable
    exact ae_of_all _ (d.scalarEulerFrozenAction_bound g B hgB h hh j)
  have hp (z : ℕ → ℝ) :
      |scalarPathAction a g d.T hT.le t (poly z)-d.scalarEulerFrozenAction g h j z|
        ≤(d.amax*B/2)*h+(Lp:ℝ)/2*X z := by
    have htime := scalarPathAction_time_bound a ha g hg.continuous.measurable d.amax B haB hgB
      d.T hT.le u t (poly z)
    have htu := (d.scalarEulerRightTime_error hT n t).1
    have hut := (d.scalarEulerRightTime_error hT n t).2
    rw [abs_sub_comm t.1 u.1,abs_of_nonneg htu] at htime
    have htime' := htime.trans (mul_le_mul_of_nonneg_left hut (by positivity))
    have hgrid := scalarPolygonal_bracket_error (fun sx=>a sx*g sx.2) (by fun_prop)
      (d.amax*B) hprodB Lp hprodL (n+1) j hj h hh z
    have he : scalarPathAction a g d.T hT.le u (poly z)-d.scalarEulerFrozenAction g h j z=
      (1/2:ℝ)*((∫ s in Ioc 0 ((j:ℝ)*h),a (s,scalarPolygonal (n+1) h z s)*g (scalarPolygonal (n+1) h z s))-
        ∑ k∈Finset.range j,∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),a (s,z k)*g (z k)) := by
      rw [scalarPathAction_polygonal,d.scalarEulerFrozenAction_integrated g h hh j z]
      dsimp only [a,u,j,scalarEulerRightTime]
      ring
    have hgrid' : |scalarPathAction a g d.T hT.le u (poly z)-d.scalarEulerFrozenAction g h j z|
        ≤(Lp:ℝ)/2*X z := by
      rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      dsimp [X]
      nlinarith [hgrid]
    have he' := abs_add_le (scalarPathAction a g d.T hT.le t (poly z)-scalarPathAction a g d.T hT.le u (poly z))
      (scalarPathAction a g d.T hT.le u (poly z)-d.scalarEulerFrozenAction g h j z)
    rw [sub_add_sub_cancel] at he'
    exact he'.trans (add_le_add htime' hgrid')
  have hip : Integrable (fun z=>(d.amax*B/2)*h+(Lp:ℝ)/2*X z) μ :=
    (integrable_const _).add (hXi.const_mul _)
  have hie : Integrable (fun z=>|scalarPathAction a g d.T hT.le t (poly z)-d.scalarEulerFrozenAction g h j z|) μ :=
    (hAi.sub hFi).abs
  have he := integral_mono_ae hie hip (ae_of_all _ hp)
  rw [integral_add (integrable_const _) (hXi.const_mul _)] at he
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul] at he
  exact he.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hXbound (show 0≤(Lp:ℝ)/2 by positivity)))

end OriginalLSVCoefficientValues
end
end LSV
