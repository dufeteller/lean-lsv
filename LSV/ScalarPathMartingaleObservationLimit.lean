import LSV.ScalarPathCompensated

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
    HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))

include hK hD hDD hb hsec hc

theorem scalarPathBracket_continuous (t : Icc (0:ℝ) d.T) :
    Continuous (d.scalarPathBracket hT t) := by
  exact (d.original_scalar_path_action_continuous hT D DD K hK hD hDD hb hsec hc
    (fun _=>1) 1 0 (by simp) (LipschitzWith.const _) t t.2.1).const_mul 2

theorem scalarPathCompensated_continuous (t : Icc (0:ℝ) d.T) :
    Continuous (d.scalarPathCompensated hT t) := by
  exact ((by fun_prop : Continuous (fun z : C(Icc (0:ℝ) d.T,ℝ)=>z t)).sub
    (by fun_prop : Continuous (fun z : C(Icc (0:ℝ) d.T,ℝ)=>z ⟨0,⟨le_rfl,hT⟩⟩))).add
    ((d.scalarPathBracket_continuous hT D DD K hK hD hDD hb hsec hc t).div_const 2)

theorem scalarPathSquareCompensated_continuous (t : Icc (0:ℝ) d.T) :
    Continuous (d.scalarPathSquareCompensated hT t) :=
  ((d.scalarPathCompensated_continuous hT D DD K hK hD hDD hb hsec hc t).pow 2).sub
    (d.scalarPathBracket_continuous hT D DD K hK hD hDD hb hsec hc t)

end OriginalRegularity

/-- Common moment budgets for both continuous-path observables, derived from
the fourth increment estimate. The auxiliary continuity premise is supplied
from H1 by the following concrete convergence theorem. -/
theorem scalarPath_martingale_observation_moments (d : OriginalLSVCoefficientValues)
    (hT : 0≤d.T) (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hA : ∀ t,Continuous (d.scalarPathBracket hT t))
    (C : ℝ) (hC : 0≤C)
    (hm : ∀ t : Icc (0:ℝ) d.T,
      (∫⁻ z,ENNReal.ofReal ((z t-z ⟨0,⟨le_rfl,hT⟩⟩)^4)
        ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal C)
    (s t : Icc (0:ℝ) d.T) (F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ) :
    (∫⁻ z,ENNReal.ofReal ((F z*(d.scalarPathCompensated hT t z-d.scalarPathCompensated hT s z))^2)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
      ENNReal.ofReal (4*‖F‖^2*(1+8*(C+(d.T*d.amax/2)^4))) ∧
    (∫⁻ z,ENNReal.ofReal ((F z*(d.scalarPathSquareCompensated hT t z-
      d.scalarPathSquareCompensated hT s z))^2) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
      ENNReal.ofReal (8*‖F‖^2*(8*(C+(d.T*d.amax/2)^4)+(d.T*d.amax)^2)) := by
  let B := 8*(C+(d.T*d.amax/2)^4)
  have hB : 0≤B := by dsimp [B]; positivity
  have hM (u : Icc (0:ℝ) d.T) : Measurable (d.scalarPathCompensated hT u) := by
    exact ((by fun_prop : Continuous (fun z : C(Icc (0:ℝ) d.T,ℝ)=>z u)).sub
      (by fun_prop : Continuous (fun z : C(Icc (0:ℝ) d.T,ℝ)=>z ⟨0,⟨le_rfl,hT⟩⟩))).measurable.add ((hA u).measurable.div_const 2)
  have hM4 (u : Icc (0:ℝ) d.T) := d.scalarPathCompensated_fourth_bound hT P u (hA u) C hC (hm u)
  have hM2 (u : Icc (0:ℝ) d.T) := lintegral_sq_bound_of_fourth (P:Measure C(Icc (0:ℝ) d.T,ℝ)) _ (hM u) B hB (hM4 u)
  have hA2 (u : Icc (0:ℝ) d.T) :
      (∫⁻ z,ENNReal.ofReal ((d.scalarPathBracket hT u z)^2) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
        ENNReal.ofReal ((d.T*d.amax)^2) := by
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((d.T*d.amax)^2)) _).trans_eq (by simp)
    intro z
    apply ENNReal.ofReal_le_ofReal
    have hsq := (sq_le_sq₀ (abs_nonneg _) (show 0≤d.T*d.amax from
      mul_nonneg hT (d.amin_pos.le.trans d.amin_le_amax))).mpr (d.scalarPathBracket_bound hT u z)
    simpa only [sq_abs] using hsq
  have hQ2 (u : Icc (0:ℝ) d.T) := lintegral_sq_weighted_sub_bound (P:Measure C(Icc (0:ℝ) d.T,ℝ))
    (fun z=>(d.scalarPathCompensated hT u z)^2) (d.scalarPathBracket hT u) (fun _=>1)
    ((hM u).pow_const 2) (hA u).measurable 1 B ((d.T*d.amax)^2) hB (by positivity)
    (by simp) (by simpa only [← pow_mul] using hM4 u) (hA2 u)
  have hQ (u : Icc (0:ℝ) d.T) : Measurable (d.scalarPathSquareCompensated hT u) :=
    ((hM u).pow_const 2).sub (hA u).measurable
  constructor
  · convert lintegral_sq_weighted_sub_bound (P:Measure C(Icc (0:ℝ) d.T,ℝ)) _ _ F (hM t) (hM s)
      ‖F‖ (1+B) (1+B) (by positivity) (by positivity) F.norm_coe_le_norm (hM2 t) (hM2 s) using 1
    congr 1; dsimp [B]; ring
  · have hQ2' (u : Icc (0:ℝ) d.T) :
        (∫⁻ z,ENNReal.ofReal ((d.scalarPathSquareCompensated hT u z)^2) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
          ENNReal.ofReal (2*(B+(d.T*d.amax)^2)) := by
      simpa only [one_mul,mul_one,one_pow,scalarPathSquareCompensated] using hQ2 u
    convert lintegral_sq_weighted_sub_bound (P:Measure C(Icc (0:ℝ) d.T,ℝ)) _ _ F (hQ t) (hQ s)
      ‖F‖ (2*(B+(d.T*d.amax)^2)) (2*(B+(d.T*d.amax)^2)) (by positivity) (by positivity)
      F.norm_coe_le_norm (hQ2' t) (hQ2' s) using 1
    congr 1; dsimp [B]; ring

/-- Both unbounded martingale observables pass to ANY subsequential limit
of the actual Euler path laws. This proves passage of expectations, not yet
that their limiting values are zero. -/
theorem scalarEuler_martingale_observations_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P))
    (s t : Icc (0:ℝ) d.T) (F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ) :
    Tendsto (fun n=>∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z)
      ∂(d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop
      (𝓝 (∫ z,F z*(d.scalarPathCompensated hT.le t z-d.scalarPathCompensated hT.le s z) ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))) ∧
    Tendsto (fun n=>∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
      ∂(d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ))) atTop
      (𝓝 (∫ z,F z*(d.scalarPathSquareCompensated hT.le t z-d.scalarPathSquareCompensated hT.le s z)
        ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))) := by
  let C := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*d.T^2
  have hC : 0≤C := by dsimp [C]; positivity
  have hM := d.scalarPathCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hQ := d.scalarPathSquareCompensated_continuous hT.le D DD K hK hD hDD hb hsec hc
  have hm (n : ℕ) (u : Icc (0:ℝ) d.T) :
      (∫⁻ z,ENNReal.ofReal ((z u-z ⟨0,⟨le_rfl,hT.le⟩⟩)^4)
        ∂(d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal C := by
    have he := d.scalarEulerContinuousLaw_fourth_moment (σ n+1) (d.scalarEulerMesh (σ n))
      (d.scalarEulerMesh_pos hT (σ n)) (d.scalarEulerMesh_covers (σ n)).ge μ₀ ⟨0,⟨le_rfl,hT.le⟩⟩ u
    apply he.trans (ENNReal.ofReal_le_ofReal _)
    dsimp [C]
    simp only [sub_zero]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u.2.1 u.2.2 2) (by positivity)
  have hb' (n : ℕ) := d.scalarPath_martingale_observation_moments hT.le
    (d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀)
    (d.scalarPathBracket_continuous hT.le D DD K hK hD hDD hb hsec hc) C hC (hm n) s t F
  constructor
  · exact probability_integral_tendsto_of_second_moment P _ hp _
      (F.continuous.mul ((hM t).sub (hM s))) _ (by positivity) (fun n=>(hb' n).1)
  · exact probability_integral_tendsto_of_second_moment P _ hp _
      (F.continuous.mul ((hQ t).sub (hQ s))) _ (by positivity) (fun n=>(hb' n).2)

end OriginalLSVCoefficientValues
end
end LSV
