import LSV.PlanarGaussianTaylorMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- A third increment moment controls entry from outside a buffer. The
estimate is about increments, so no position moment is needed. -/
theorem planar_exterior_entry_of_third_moment
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] (z : ℝ × ℝ)
    (R gap B : ℝ) (hgap : 0 < gap) (hz : R+gap ≤ ‖z‖)
    (hi : Integrable (fun y => ‖y-z‖^3) μ)
    (hB : (∫ y, ‖y-z‖^3 ∂μ) ≤ B) :
    μ.real (Metric.ball 0 R) ≤ B/gap^3 := by
  have hdist (y : ℝ × ℝ) (hy : y ∈ Metric.ball 0 R) : gap ≤ ‖y-z‖ := by
    have hy' : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    have htri := norm_sub_norm_le z y
    rw [norm_sub_rev] at htri
    linarith
  have hlower : gap^3 * μ.real (Metric.ball 0 R) ≤
      ∫ y in Metric.ball 0 R, ‖y-z‖^3 ∂μ := by
    calc
      _ = ∫ y in Metric.ball 0 R, gap^3 ∂μ := by simp [integral_const, mul_comm]
      _ ≤ _ := integral_mono_ae (integrable_const _) hi.integrableOn
        (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
          (fun y hy => pow_le_pow_left₀ hgap.le (hdist y hy) 3))
  have hwhole : (∫ y in Metric.ball 0 R, ‖y-z‖^3 ∂μ) ≤ ∫ y, ‖y-z‖^3 ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun y => by positivity)) hi
  exact (le_div_iff₀ (pow_pos hgap 3)).mpr (by
    simpa only [mul_comm] using hlower.trans (hwhole.trans hB))

namespace PlanarCoefficientField

/-- The real time-integrated Gaussian Euler transition has a vanishing
exterior inflow budget. Time continuity is not an input. -/
theorem eulerStep_exterior_entry_bound (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hh : 0 < h) (hT : h ≤ T)
    (hbd : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ i z, ‖d.drift i (s,z)‖ ≤ K)
    (hbc : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ i z, ‖d.covariance i (s,z)‖ ≤ K)
    (hell : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ z, ∀ u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z : ℝ × ℝ) (R gap : ℝ) (hgap : 0 < gap) (hz : R+gap ≤ ‖z‖) :
    (d.eulerStep t h).kernel z (Metric.ball 0 R) ≤
      ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h/gap^3) := by
  have hb := planar_exterior_entry_of_third_moment ((d.eulerStep t h).kernel z)
    z R gap _ hgap hz ((d.eulerStep t h).kernel_increment_norm_third_integrable z)
    (d.eulerStep_norm_third_moment ε K T t h hε hK hh hT hbd hbc hell z)
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact hb

/-- Integrating the far-field estimate costs only the total reference
mass. There is no tail moment or spatial decay assumption on that law. -/
theorem eulerStep_exterior_inflow_bound (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hh : 0 < h) (hT : h ≤ T)
    (hbd : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ i z, ‖d.drift i (s,z)‖ ≤ K)
    (hbc : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ i z, ‖d.covariance i (s,z)‖ ≤ K)
    (hell : ∀ᵐ s ∂volume.restrict (Ioc t (t+h)), ∀ z, ∀ u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ : Measure (ℝ × ℝ)) (R gap : ℝ) (hgap : 0 < gap) :
    ((d.eulerStep t h).kernel ∘ₘ μ.restrict {z | R+gap ≤ ‖z‖}) (Metric.ball 0 R) ≤
      ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h/gap^3) * μ univ := by
  have hE : MeasurableSet {z : ℝ × ℝ | R+gap ≤ ‖z‖} :=
    measurableSet_le measurable_const continuous_norm.measurable
  rw [Measure.bind_apply Metric.isOpen_ball.measurableSet (d.eulerStep t h).kernel.aemeasurable]
  calc
    _ ≤ ∫⁻ z in {z : ℝ × ℝ | R+gap ≤ ‖z‖},
        ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h/gap^3) ∂μ := by
      apply lintegral_mono_ae
      exact ae_restrict_of_forall_mem hE (fun z hz =>
        d.eulerStep_exterior_entry_bound ε K T t h hε hK hh hT hbd hbc hell z R gap hgap hz)
    _ = ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h/gap^3) *
        μ {z | R+gap ≤ ‖z‖} := by simp
    _ ≤ _ := by
      exact mul_le_mul le_rfl (measure_mono (subset_univ {z : ℝ × ℝ | R+gap ≤ ‖z‖}))
        (by positivity) (by positivity)


/-- Summing actual far-field inflows over a mesh costs `O(sqrt h)`,
using only that the reference laws have unit mass. -/
theorem eulerStep_exterior_inflow_sum_bound (d : PlanarCoefficientField)
    (ε K T h : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (hh : 0 < h) (hT : h ≤ T)
    (N : ℕ) (hNh : (N : ℝ)*h ≤ T) (t : ℕ → ℝ)
    (hbd : ∀ k < N, ∀ᵐ s ∂volume.restrict (Ioc (t k) (t k+h)),
      ∀ i z, ‖d.drift i (s,z)‖ ≤ K)
    (hbc : ∀ k < N, ∀ᵐ s ∂volume.restrict (Ioc (t k) (t k+h)),
      ∀ i z, ‖d.covariance i (s,z)‖ ≤ K)
    (hell : ∀ k < N, ∀ᵐ s ∂volume.restrict (Ioc (t k) (t k+h)),
      ∀ z, ∀ u v : ℝ,
      ε*(u^2+v^2) ≤ d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (q : ℕ → ProbabilityMeasure (ℝ × ℝ)) (R gap : ℝ) (hgap : 0 < gap) :
    (∑ k ∈ Finset.range N,
      ((d.eulerStep (t k) h).kernel ∘ₘ
        (q k : Measure (ℝ × ℝ)).restrict {z | R+gap ≤ ‖z‖}) (Metric.ball 0 R)) ≤
      ENNReal.ofReal (24*Real.exp (K*(Real.sqrt T+1/2))*T*Real.sqrt h/gap^3) := by
  let C := 24*Real.exp (K*(Real.sqrt T+1/2))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (C*h*Real.sqrt h/gap^3) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [C] using d.eulerStep_exterior_inflow_bound ε K T (t k) h hε hK hh hT
        (hbd k (Finset.mem_range.mp hk)) (hbc k (Finset.mem_range.mp hk))
        (hell k (Finset.mem_range.mp hk)) (q k) R gap hgap
    _ = ENNReal.ofReal ((N : ℝ)*(C*h*Real.sqrt h/gap^3)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k hk => by positivity)]
      simp
    _ ≤ ENNReal.ofReal (C*T*Real.sqrt h/gap^3) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = ((N : ℝ)*h)*(C*Real.sqrt h/gap^3) := by ring
        _ ≤ T*(C*Real.sqrt h/gap^3) :=
          mul_le_mul_of_nonneg_right hNh (by positivity)
        _ = _ := by ring

/-- The summed actual far-field inflows tend to zero along any vanishing
mesh with bounded total duration. Coefficients may be merely measurable
in time; only the displayed cellwise bounds are used. -/
theorem eulerStep_exterior_inflow_sum_tendsto
    (d : ℕ → PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0 < ε) (hK : 0 ≤ K)
    (h : ℕ → ℝ) (hh : ∀ j, 0 < h j) (hT : ∀ j, h j ≤ T)
    (hh0 : Tendsto h atTop (𝓝 0))
    (N : ℕ → ℕ) (hNh : ∀ j, (N j : ℝ)*h j ≤ T) (t : ℕ → ℕ → ℝ)
    (hbd : ∀ j k, k < N j → ∀ᵐ s ∂volume.restrict (Ioc (t j k) (t j k+h j)),
      ∀ i z, ‖(d j).drift i (s,z)‖ ≤ K)
    (hbc : ∀ j k, k < N j → ∀ᵐ s ∂volume.restrict (Ioc (t j k) (t j k+h j)),
      ∀ i z, ‖(d j).covariance i (s,z)‖ ≤ K)
    (hell : ∀ j k, k < N j → ∀ᵐ s ∂volume.restrict (Ioc (t j k) (t j k+h j)),
      ∀ z, ∀ u v : ℝ,
      ε*(u^2+v^2) ≤ (d j).covariance 0 (s,z)*u^2+
        2*(d j).covariance 1 (s,z)*u*v+(d j).covariance 2 (s,z)*v^2)
    (q : ℕ → ℕ → ProbabilityMeasure (ℝ × ℝ))
    (R gap : ℝ) (hgap : 0 < gap) :
    Tendsto (fun j => ∑ k ∈ Finset.range (N j),
      (((d j).eulerStep (t j k) (h j)).kernel ∘ₘ
        (q j k : Measure (ℝ × ℝ)).restrict {z | R+gap ≤ ‖z‖}) (Metric.ball 0 R))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun j => Real.sqrt (h j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hh0
  have hc : Tendsto
      (fun j => 24*Real.exp (K*(Real.sqrt T+1/2))*T*Real.sqrt (h j)/gap^3)
      atTop (𝓝 0) := by
    simpa using (hs.const_mul (24*Real.exp (K*(Real.sqrt T+1/2))*T)).div_const (gap^3)
  have hE : Tendsto (fun j => ENNReal.ofReal
      (24*Real.exp (K*(Real.sqrt T+1/2))*T*Real.sqrt (h j)/gap^3))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE (fun j => bot_le)
    (fun j => (d j).eulerStep_exterior_inflow_sum_bound ε K T (h j) hε hK
      (hh j) (hT j) (N j) (hNh j) (t j) (hbd j) (hbc j) (hell j) (q j) R gap hgap)

end PlanarCoefficientField
end
end LSV
