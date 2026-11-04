import LSV.PlanarGaussianFourthMoments
import LSV.PlanarGaussianTower
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace LSV
noncomputable section

/-- The conditional expectation formula is proved from condDistrib, not
postulated as a Markov property of a candidate chain. -/
theorem planarGaussian_condExp_next (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (n : ℕ)
    (F : ((i : Finset.Iic n)→ℝ×ℝ)×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable (fun z : ℕ→ℝ×ℝ=>F (frestrictLe n z,z (n+1)))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
      (fun z=>F (frestrictLe n z,z (n+1)))
      =ᵐ[(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))]
        (fun z=>∫y,F (frestrictLe n z,y) ∂(d n).kernel (z n)) := by
  rw [piLE_eq_comap_frestrictLe]
  have he:=condExp_prod_ae_eq_integral_condDistrib (measurable_frestrictLe n)
    (Y:=fun z : ℕ→ℝ×ℝ=>z (n+1)) (measurable_pi_apply (n+1)).aemeasurable
    hF.stronglyMeasurable hi
  have hk:=ae_of_ae_map (measurable_frestrictLe n).aemeasurable
    (planarGaussianTrajectoryLaw_condDistrib d μ₀ n)
  filter_upwards [he,hk] with z hz hzk
  rw [hz,hzk]
  rfl

def planarGaussianInnovation (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ := (d n).centeredProjection v (z n) (z (n+1))

theorem planarGaussianInnovation_measurable (d : ℕ→PlanarGaussianStep)
    (v : ℝ×ℝ) (n : ℕ) : Measurable (planarGaussianInnovation d v n) := by
  have hx:=(d n).meanX_measurable
  have hy:=(d n).meanY_measurable
  unfold planarGaussianInnovation PlanarGaussianStep.centeredProjection
  fun_prop

/-- Fourth moments of the true innovations are controlled solely by
step amplitudes. The initial law may have no moments. -/
theorem planarGaussianInnovation_fourth (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (n : ℕ)
    (V : ℝ) (hV : 0≤V) (hb : ∀z,(d n).projectedVariance v z≤V) :
    MemLp (planarGaussianInnovation d v n) 4
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) ∧
    Integrable (fun z=>(planarGaussianInnovation d v n z)^4)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) ∧
    (∫z,(planarGaussianInnovation d v n z)^4
      ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)))≤planarGaussianFourthConstant*V^2 := by
  let P:Measure (ℕ→ℝ×ℝ):=(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
  let F : ((i : Finset.Iic n)→ℝ×ℝ)×(ℝ×ℝ)→ℝ≥0∞:=fun zy=>
    ENNReal.ofReal (((d n).centeredProjection v (zy.1 ⟨n,by simp⟩) zy.2)^4)
  have hF:Measurable F:=by
    have hx:=(d n).meanX_measurable
    have hy:=(d n).meanY_measurable
    dsimp [F,PlanarGaussianStep.centeredProjection]
    fun_prop
  have hbound : (∫⁻z,ENNReal.ofReal ((planarGaussianInnovation d v n z)^4) ∂P)≤
      ENNReal.ofReal (planarGaussianFourthConstant*V^2):=by
    change (∫⁻z,F (frestrictLe n z,z (n+1)) ∂P)≤_
    rw [planarGaussian_lintegral_next d μ₀ n F hF]
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal (planarGaussianFourthConstant*V^2))
      (fun z=>?_)).trans_eq (by simp)
    change (∫⁻y,ENNReal.ofReal (((d n).centeredProjection v (z n) y)^4) ∂(d n).kernel (z n))≤_
    rw [←ofReal_integral_eq_lintegral_ofReal ((d n).kernel_projection_fourth_integrable v (z n))
      (ae_of_all _ (fun y=>by positivity))]
    apply ENNReal.ofReal_le_ofReal
    exact ((d n).kernel_projection_fourth_bound v (z n)).trans
      (mul_le_mul_of_nonneg_left
        (sq_le_sq₀ ((d n).projectedVariance_nonneg v (z n)) hV |>.mpr (hb (z n)))
        planarGaussianFourthConstant_pos.le)
  have hi:Integrable (fun z=>(planarGaussianInnovation d v n z)^4) P:=by
    refine ⟨((planarGaussianInnovation_measurable d v n).pow_const 4).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp only [Real.norm_eq_abs]
    have he (z : ℕ→ℝ×ℝ) : |(planarGaussianInnovation d v n z)^4|=(planarGaussianInnovation d v n z)^4:=
      abs_of_nonneg (by positivity)
    simp_rw [he]
    exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
  have hLp : MemLp (planarGaussianInnovation d v n) 4 P:=by
    apply (integrable_norm_rpow_iff (planarGaussianInnovation_measurable d v n).aestronglyMeasurable
      (by norm_num : (4:ℝ≥0∞)≠0) (by norm_num : (4:ℝ≥0∞)≠⊤)).mp
    change Integrable (fun z=>‖planarGaussianInnovation d v n z‖^(4:ℝ)) P
    have he (z : ℕ→ℝ×ℝ) : ‖planarGaussianInnovation d v n z‖^(4:ℝ)=(planarGaussianInnovation d v n z)^4:=by
      rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,Real.norm_eq_abs]
      exact (by decide : Even (4:ℕ)).pow_abs _
    simpa only [he] using hi
  refine ⟨hLp,hi,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun z=>by positivity))] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg planarGaussianFourthConstant_pos.le (sq_nonneg V))).mp hbound

theorem planarGaussianInnovation_condExp_zero (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (n : ℕ)
    (V : ℝ) (hV : 0≤V) (hb : ∀z,(d n).projectedVariance v z≤V) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) (planarGaussianInnovation d v n)
      =ᵐ[(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))] (fun _=>0) := by
  let F : ((i : Finset.Iic n)→ℝ×ℝ)×(ℝ×ℝ)→ℝ:=fun zy=>
    (d n).centeredProjection v (zy.1 ⟨n,by simp⟩) zy.2
  have hF:Measurable F:=by
    have hx:=(d n).meanX_measurable
    have hy:=(d n).meanY_measurable
    dsimp [F,PlanarGaussianStep.centeredProjection]
    fun_prop
  have hi:=(planarGaussianInnovation_fourth d μ₀ v n V hV hb).1.integrable (by norm_num)
  have hh:=planarGaussian_condExp_next d μ₀ n F hF hi
  exact hh.trans (ae_of_all _ (fun z=>(d n).kernel_projection_mean v (z n)))

theorem planarGaussianInnovation_condExp_square (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (n : ℕ)
    (V : ℝ) (hV : 0≤V) (hb : ∀z,(d n).projectedVariance v z≤V) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
      (fun z=>(planarGaussianInnovation d v n z)^2)
      =ᵐ[(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))]
        (fun z=>(d n).projectedVariance v (z n)) := by
  let F : ((i : Finset.Iic n)→ℝ×ℝ)×(ℝ×ℝ)→ℝ:=fun zy=>
    ((d n).centeredProjection v (zy.1 ⟨n,by simp⟩) zy.2)^2
  have hF:Measurable F:=by
    have hx:=(d n).meanX_measurable
    have hy:=(d n).meanY_measurable
    dsimp [F,PlanarGaussianStep.centeredProjection]
    fun_prop
  have h2:MemLp (planarGaussianInnovation d v n) 2
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)):=
    (planarGaussianInnovation_fourth d μ₀ v n V hV hb).1.mono_exponent (by norm_num)
  have hh:=planarGaussian_condExp_next d μ₀ n F hF h2.integrable_sq
  exact hh.trans (ae_of_all _ (fun z=>(d n).kernel_projection_second v (z n)))

end
end LSV
