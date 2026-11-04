import LSV.PlanarGaussianQuadraticCompensator

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A bound on squared amplitudes yields a bound on every projected
variance, with constants independent of the current state. -/
theorem PlanarGaussianStep.projectedVariance_le_of_amplitude
    (d : PlanarGaussianStep) (v z : ℝ×ℝ) (A : ℝ) (hA : 0≤A)
    (hx : (d.lowerXX z)^2≤A) (hy : (d.lowerYX z)^2≤A) (hz : (d.lowerYY z)^2≤A) :
    d.projectedVariance v z≤3*(v.1^2+v.2^2)*A := by
  have h1:=mul_le_mul_of_nonneg_left hx (sq_nonneg v.1)
  have h2:=mul_le_mul_of_nonneg_left hy (sq_nonneg v.2)
  have h3:=mul_le_mul_of_nonneg_left hz (sq_nonneg v.2)
  have hc:=sq_nonneg (v.1*d.lowerXX z-v.2*d.lowerYX z)
  have ha:=mul_nonneg (sq_nonneg v.1) hA
  unfold PlanarGaussianStep.projectedVariance
  nlinarith

def planarGaussianCrossBracket (d : ℕ→PlanarGaussianStep)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  ∑k∈Finset.range n,(d k).lowerXX (z k)*(d k).lowerYX (z k)

def planarGaussianCrossCompensated (d : ℕ→PlanarGaussianStep)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  planarGaussianCompensated d (1,0) n z*planarGaussianCompensated d (0,1) n z-
    planarGaussianCrossBracket d n z

theorem planarGaussianCompensated_add_coordinates (d : ℕ→PlanarGaussianStep)
    (n : ℕ) (z : ℕ→ℝ×ℝ) :
    planarGaussianCompensated d (1,1) n z=
      planarGaussianCompensated d (1,0) n z+planarGaussianCompensated d (0,1) n z := by
  unfold planarGaussianCompensated
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [planarGaussianInnovation,PlanarGaussianStep.centeredProjection]
  ring

theorem planarGaussianBracket_add_coordinates (d : ℕ→PlanarGaussianStep)
    (n : ℕ) (z : ℕ→ℝ×ℝ) :
    planarGaussianBracket d (1,1) n z=
      planarGaussianBracket d (1,0) n z+planarGaussianBracket d (0,1) n z+
        2*planarGaussianCrossBracket d n z := by
  unfold planarGaussianBracket planarGaussianCrossBracket
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [PlanarGaussianStep.projectedVariance]
  ring

/-- Cross-variation is derived by polarization of three verified
quadratic martingales on the very same Gaussian trajectory law. -/
theorem planarGaussianCrossCompensated_martingale (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (A : ℕ→ℝ) (hA : ∀k,0≤A k)
    (hb : ∀k z,(d k).lowerXX z^2≤A k ∧ (d k).lowerYX z^2≤A k ∧ (d k).lowerYY z^2≤A k) :
    Martingale (planarGaussianCrossCompensated d) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have hQ (v : ℝ×ℝ):Martingale (planarGaussianSquareCompensated d v)
      (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)):=
    planarGaussianSquareCompensated_martingale d μ₀ v
      (fun k=>3*(v.1^2+v.2^2)*A k) (fun k=>mul_nonneg (by positivity) (hA k))
      (fun k z=>(d k).projectedVariance_le_of_amplitude v z (A k) (hA k)
        (hb k z).1 (hb k z).2.1 (hb k z).2.2)
  have h:=(((hQ (1,1)).sub (hQ (1,0))).sub (hQ (0,1))).smul (1/2:ℝ)
  have he : (1/2:ℝ) • ((planarGaussianSquareCompensated d (1,1)-
      planarGaussianSquareCompensated d (1,0))-planarGaussianSquareCompensated d (0,1))=
      planarGaussianCrossCompensated d:=by
    funext n z
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,planarGaussianSquareCompensated,
      planarGaussianCrossCompensated]
    rw [planarGaussianCompensated_add_coordinates,planarGaussianBracket_add_coordinates]
    ring
  rw [he] at h
  exact h

/-- Common amplitude budgets provide both coordinate martingales, both
quadratic compensators and their cross compensator without any initial moment. -/
theorem planarGaussian_covariance_martingales (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (A : ℕ→ℝ) (hA : ∀k,0≤A k)
    (hb : ∀k z,(d k).lowerXX z^2≤A k ∧ (d k).lowerYX z^2≤A k ∧ (d k).lowerYY z^2≤A k) :
    (∀v : ℝ×ℝ,Martingale (planarGaussianCompensated d v) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))) ∧
    (∀v : ℝ×ℝ,Martingale (planarGaussianSquareCompensated d v) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))) ∧
    Martingale (planarGaussianCrossCompensated d) (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have hbV (v : ℝ×ℝ) (k : ℕ) (z : ℝ×ℝ) :
      (d k).projectedVariance v z≤3*(v.1^2+v.2^2)*A k:=
    (d k).projectedVariance_le_of_amplitude v z (A k) (hA k)
      (hb k z).1 (hb k z).2.1 (hb k z).2.2
  exact ⟨fun v=>planarGaussianCompensated_martingale d μ₀ v
      (fun k=>3*(v.1^2+v.2^2)*A k) (fun k=>mul_nonneg (by positivity) (hA k)) (hbV v),
    fun v=>planarGaussianSquareCompensated_martingale d μ₀ v
      (fun k=>3*(v.1^2+v.2^2)*A k) (fun k=>mul_nonneg (by positivity) (hA k)) (hbV v),
    planarGaussianCrossCompensated_martingale d μ₀ A hA hb⟩

end
end LSV
