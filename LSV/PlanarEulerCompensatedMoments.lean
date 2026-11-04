import LSV.PlanarEulerCompensated

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

theorem eulerCompensated_measurable (d : PlanarCoefficientField) (h : ℝ)
    (v : ℝ×ℝ) (n : ℕ) : Measurable (d.eulerCompensated h v n) :=
  ((planarGaussianCompensated_adapted (fun k=>d.eulerStep ((k:ℝ)*h) h) v n).mono
    (piLE.le n)).measurable

theorem eulerCovarianceSum_measurable (d : PlanarCoefficientField) (h : ℝ)
    (i : Fin 3) (n : ℕ) : Measurable (d.eulerCovarianceSum h i n) := by
  unfold eulerCovarianceSum
  exact Finset.measurable_sum _ (fun k _=>
    (planarCellIntegral_measurable _ (d.covariance_measurable i) _ h).comp
      (measurable_pi_apply k))

theorem eulerCovarianceSum_bound (d : PlanarCoefficientField) (h K : ℝ) (hh : 0≤h)
    (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (i : Fin 3) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    |d.eulerCovarianceSum h i n z|≤(n:ℝ)*h*K := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑k∈Finset.range n,|planarCellIntegral (d.covariance i) ((k:ℝ)*h) h (z k)|)
        ≤∑k∈Finset.range n,h*K := by
      exact Finset.sum_le_sum (fun k _=>planarCellIntegral_norm_bound _ _ h K hh
        ((hb.filter_mono ae_restrict_le).mono (fun s hs=>hs i)) _)
    _=(n:ℝ)*h*K:=by simp [mul_assoc]

theorem eulerCovarianceSum_integrable (d : PlanarCoefficientField) (h K : ℝ) (hh : 0≤h)
    (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (i : Fin 3) (n : ℕ) :
    Integrable (d.eulerCovarianceSum h i n) (d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)) := by
  exact (integrable_const ((n:ℝ)*h*K)).mono'
    (d.eulerCovarianceSum_measurable h i n).aestronglyMeasurable
    (ae_of_all _ (fun z=>d.eulerCovarianceSum_bound h K hh hb i n z))

theorem eulerCompensated_memLp_four (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (v : ℝ×ℝ) (n : ℕ) :
    MemLp (d.eulerCompensated h v n) 4 (d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)) := by
  apply planarGaussianCompensated_memLp_four _ μ₀ v
    (fun _=>3*(v.1^2+v.2^2)*(h*K)) (fun _=>by positivity)
  intro k z
  have ha:=d.eulerStep_amplitude_squared_bound ((k:ℝ)*h) h ε K hh hε
    (hbc.filter_mono ae_restrict_le) (hell.filter_mono ae_restrict_le) z
  exact PlanarGaussianStep.projectedVariance_le_of_amplitude _ v z (h*K)
    (mul_nonneg hh.le hK) ha.1 ha.2.1 ha.2.2

theorem eulerCompensated_second_identity (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (v : ℝ×ℝ) (n : ℕ) :
    (∫z,(d.eulerCompensated h v n z)^2 ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))=
      ∫z,d.eulerProjectedCovarianceSum h v n z ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have hb (k : ℕ) (z : ℝ×ℝ) :
      (d.eulerStep ((k:ℝ)*h) h).projectedVariance v z≤3*(v.1^2+v.2^2)*(h*K):=by
    have ha:=d.eulerStep_amplitude_squared_bound ((k:ℝ)*h) h ε K hh hε
      (hbc.filter_mono ae_restrict_le) (hell.filter_mono ae_restrict_le) z
    exact PlanarGaussianStep.projectedVariance_le_of_amplitude _ v z (h*K)
      (mul_nonneg hh.le hK) ha.1 ha.2.1 ha.2.2
  have he:=(planarGaussianCompensated_second_moment _ μ₀ v
    (fun _=>3*(v.1^2+v.2^2)*(h*K)) (fun _=>by positivity) hb n).1
  simpa only [eulerCompensated,eulerTrajectoryLaw,
    d.eulerBracket_eq_cell_covariance ε K h hε hh hbc hell] using he

/-- The sharp coordinate budget needs no moment of the initial state. -/
theorem eulerCompensated_coordinate_second_bound (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1)) (n : ℕ)
    (T : ℝ) (hn : (n:ℝ)*h≤T) :
    (∫z,(d.eulerCompensated h v n z)^2 ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))≤T*K := by
  rw [d.eulerCompensated_second_identity ε K h hε hK hh hbc hell μ₀ v n]
  have hi (i : Fin 3) : (∫z,d.eulerCovarianceSum h i n z
      ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))≤T*K:=by
    apply (integral_mono (d.eulerCovarianceSum_integrable h K hh.le hbc μ₀ i n)
      (integrable_const (T*K)) (fun z=>
        (le_abs_self _).trans ((d.eulerCovarianceSum_bound h K hh.le hbc i n z).trans
          (mul_le_mul_of_nonneg_right hn hK)))).trans_eq
    simp
  rcases hv with rfl|rfl
  · simpa [eulerProjectedCovarianceSum] using hi 0
  · simpa [eulerProjectedCovarianceSum] using hi 2

end PlanarCoefficientField
end
end LSV
