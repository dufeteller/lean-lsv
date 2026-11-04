import LSV.JoinedCoefficientDerivativeBounds

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem extendedFactorDrift_ae_bound (T : ℝ) (f : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |f z| ≤ K) :
    ∀ᵐ z ∂volume, |extendedFactorDrift T f z| ≤ K := by
  have hs := (ae_restrict_iff' (measurableSet_Icc.preimage measurable_fst)).mp hb
  filter_upwards [hs] with z hz
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedFactorDrift,ite_eq_left ht] using hz ht
  · simpa only [extendedFactorDrift,ite_eq_right ht,abs_zero] using hK

theorem ae_bounded_factor_locallyIntegrable (f : ℝ × ℝ → ℝ) (hm : Measurable f)
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ᵐ z ∂volume, |f z| ≤ K) :
    LocallyIntegrable f volume := by
  apply ae_factor_growth_locallyIntegrable f hm
  intro e he
  refine ⟨K,hK,?_⟩
  filter_upwards [hb] with z hz
  exact hz.trans (le_mul_of_one_le_right hK
    (Real.one_le_exp_iff.mpr (mul_nonneg he.le (sq_nonneg z.2))))

def originalLocalVarianceApproximation (T amin : ℝ) (n : ℕ) (a : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  joinedCoefficientApproximation n (extendedFactorDiffusion T amin a) amin

theorem local_variance_time_extension_bounds (T amin amax : ℝ)
    (hab : amin ≤ amax) (a : ℝ × ℝ → ℝ)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax) :
    ∀ z, amin ≤ extendedFactorDiffusion T amin a z ∧
      extendedFactorDiffusion T amin a z ≤ amax := by
  intro z
  by_cases ht : z.1 ∈ Icc 0 T
  · simpa only [extendedFactorDiffusion,ite_eq_left ht] using ha z.1 ht z.2
  · simpa only [extendedFactorDiffusion,ite_eq_right ht] using And.intro le_rfl hab

/-- Both weak derivative identities are derived after the actual constant
time extension. In particular no time derivative of a or of its spatial
derivatives is required at t=0 or t=T. -/
theorem local_variance_time_extension_two_derivatives
    (T amin amax K : ℝ) (hmin : 0 < amin) (hab : amin ≤ amax) (hK : 0 ≤ K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |D z|+|DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    HasWeakDirectionalDerivative (extendedFactorDiffusion T amin a) (extendedFactorDrift T D) (0,1) ∧
      HasWeakDirectionalDerivative (extendedFactorDrift T D) (extendedFactorDrift T DD) (0,1) := by
  have hbD := extendedFactorDrift_ae_bound T D K hK (hb.mono fun z hz => by linarith [abs_nonneg (DD z)])
  have hbDD := extendedFactorDrift_ae_bound T DD K hK (hb.mono fun z hz => by linarith [abs_nonneg (D z)])
  have hiD := ae_bounded_factor_locallyIntegrable _ (extendedFactorDrift_measurable T D hDm) K hK hbD
  have hiDD := ae_bounded_factor_locallyIntegrable _ (extendedFactorDrift_measurable T DD hDDm) K hK hbDD
  have hbounds := local_variance_time_extension_bounds T amin amax hab a ha
  have hia := factorGrowth_locallyIntegrable _ (extendedFactorDiffusion_measurable T amin a ham)
    (bounded_positive_factor_growth _ amax (hmin.le.trans hab)
      (fun z => ⟨hmin.trans_le (hbounds z).1,(hbounds z).2⟩))
  refine ⟨constant_time_extension_weak_derivative T amin a D hia hiD (hsec.mono fun _ h => h.1),?_⟩
  exact constant_time_extension_weak_derivative T 0 D DD hiD hiDD (hsec.mono fun _ h => h.2)

/-- Concrete periodic local variances from the original value and weak
derivative assumptions. Bounds concern the entire periodic lift, not just
its centred cell. The same sequence converges for the values and both
spatial derivatives; no scalar PDE solution is an input. -/
theorem originalLocalVarianceApproximation_properties
    (T amin amax K : ℝ) (hmin : 0 < amin) (hab : amin ≤ amax) (hK : 0 ≤ K)
    (a D DD : ℝ × ℝ → ℝ) (ham : Measurable a) (hDm : Measurable D) (hDDm : Measurable DD)
    (ha : ∀ t ∈ Icc 0 T, ∀ x, amin ≤ a (t,x) ∧ a (t,x) ≤ amax)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T}, |D z|+|DD z| ≤ K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasWeakScalarDerivative (fun x => a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x))) :
    (∀ n, ContDiff ℝ ∞ (originalLocalVarianceApproximation T amin n a)) ∧
    (∀ n t, Function.Periodic (fun x => originalLocalVarianceApproximation T amin n a (t,x))
      (2*driftTorusRadius n)) ∧
    (∀ n z, amin ≤ originalLocalVarianceApproximation T amin n a z ∧
      originalLocalVarianceApproximation T amin n a z ≤ amax) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n t x,
      |deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s)) x|+
        |deriv (deriv (fun s => originalLocalVarianceApproximation T amin n a (t,s))) x| ≤ C) ∧
    (∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1 ∈ Icc 0 T},
      Tendsto (fun n => originalLocalVarianceApproximation T amin n a z) atTop (𝓝 (a z)) ∧
      Tendsto (fun n => deriv (fun s => originalLocalVarianceApproximation T amin n a (z.1,s)) z.2)
        atTop (𝓝 (D z)) ∧
      Tendsto (fun n => deriv (deriv (fun s => originalLocalVarianceApproximation T amin n a (z.1,s))) z.2)
        atTop (𝓝 (DD z))) := by
  let f := extendedFactorDiffusion T amin a
  let E := extendedFactorDrift T D
  let EE := extendedFactorDrift T DD
  have hm := extendedFactorDiffusion_measurable T amin a ham
  have hEm := extendedFactorDrift_measurable T D hDm
  have hEEm := extendedFactorDrift_measurable T DD hDDm
  obtain ⟨hw,hww⟩ := local_variance_time_extension_two_derivatives T amin amax K hmin hab hK
    a D DD ham hDm hDDm ha hb hsec
  have hbounds := local_variance_time_extension_bounds T amin amax hab a ha
  have hbf : ∀ z, |f z| ≤ amax := fun z => by
    rw [abs_of_pos (hmin.trans_le (hbounds z).1)]
    exact (hbounds z).2
  have hbE := extendedFactorDrift_ae_bound T D K hK (hb.mono fun z hz => by linarith [abs_nonneg (DD z)])
  have hbEE := extendedFactorDrift_ae_bound T DD K hK (hb.mono fun z hz => by linarith [abs_nonneg (D z)])
  refine ⟨fun n => joinedCoefficientApproximation_smooth n f amin hw.1,
    fun n t => joinedCoefficientApproximation_periodic n f amin t,
    fun n z => joinedCoefficientApproximation_bounds n f hm amin amax amin ⟨le_rfl,hab⟩ hbounds z.1 z.2,
    joinedCoefficientApproximation_uniform_two_derivatives f E EE hm hEm hEEm hw hww
      amin amax K (hmin.le.trans hab) hK hbf hbE hbEE,?_⟩
  filter_upwards [(joinedCoefficientApproximation_ae_tendsto f hw.1 amin).filter_mono ae_restrict_le,
    (joinedCoefficientApproximation_two_derivatives_ae_tendsto f E EE hw hww amin).filter_mono ae_restrict_le,
    ae_restrict_mem (measurableSet_Icc.preimage measurable_fst)] with z hz hdz ht
  have hv := And.intro hz hdz
  simpa only [originalLocalVarianceApproximation,f,E,EE,extendedFactorDiffusion,extendedFactorDrift,
    ite_eq_left ht] using hv

end
end LSV
