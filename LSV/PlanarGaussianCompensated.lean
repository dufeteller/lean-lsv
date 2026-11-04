import LSV.PlanarGaussianConditionalMoments
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem planarGaussian_eval_measurable_past (k n : ℕ) (hkn : k≤n) :
    Measurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n] (fun z : ℕ→ℝ×ℝ=>z k) := by
  rw [piLE_eq_comap_frestrictLe]
  exact (measurable_pi_apply (⟨k,Finset.mem_Iic.mpr hkn⟩:Finset.Iic n)).comp
    (comap_measurable (frestrictLe (π:=fun _ : ℕ=>ℝ×ℝ) n))

theorem planarGaussianInnovation_measurable_past (d : ℕ→PlanarGaussianStep)
    (v : ℝ×ℝ) (k n : ℕ) (hkn : k+1≤n) :
    Measurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n] (planarGaussianInnovation d v k) := by
  unfold planarGaussianInnovation
  exact ((d k).centeredProjection_measurable v).comp
    ((planarGaussian_eval_measurable_past k n (by omega)).prodMk
      (planarGaussian_eval_measurable_past (k+1) n hkn))

def planarGaussianCompensated (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ := ∑k∈Finset.range n,planarGaussianInnovation d v k z

def planarGaussianBracket (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ := ∑k∈Finset.range n,(d k).projectedVariance v (z k)

theorem planarGaussianCompensated_adapted (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianCompensated d v) := by
  intro n
  apply Measurable.stronglyMeasurable
  unfold planarGaussianCompensated
  exact Finset.measurable_sum _ (fun k hk=>planarGaussianInnovation_measurable_past d v k n
    (by simpa using Finset.mem_range.mp hk))

theorem planarGaussianBracket_adapted (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianBracket d v) := by
  intro n
  apply Measurable.stronglyMeasurable
  unfold planarGaussianBracket
  exact Finset.measurable_sum _ (fun k hk=>((d k).projectedVariance_measurable v).comp
    (planarGaussian_eval_measurable_past k n (Nat.le_of_lt (Finset.mem_range.mp hk))))

theorem planarGaussianCompensated_memLp_four (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hV : ∀k,0≤V k) (hb : ∀k z,(d k).projectedVariance v z≤V k) (n : ℕ) :
    MemLp (planarGaussianCompensated d v n) 4
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  exact memLp_finsetSum _ (fun k _=>(planarGaussianInnovation_fourth d μ₀ v k (V k) (hV k) (hb k)).1)

theorem planarGaussianBracket_bounds (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hb : ∀k z,(d k).projectedVariance v z≤V k) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    0≤planarGaussianBracket d v n z ∧
      planarGaussianBracket d v n z≤∑k∈Finset.range n,V k := by
  exact ⟨Finset.sum_nonneg (fun k _=>(d k).projectedVariance_nonneg v (z k)),
    Finset.sum_le_sum (fun k _=>hb k (z k))⟩

theorem planarGaussianBracket_integrable (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hb : ∀k z,(d k).projectedVariance v z≤V k) (n : ℕ) :
    Integrable (planarGaussianBracket d v n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  apply (integrable_const (∑k∈Finset.range n,V k)).mono'
    (((planarGaussianBracket_adapted d v n).mono (piLE.le n)).aestronglyMeasurable)
  exact ae_of_all _ (fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (planarGaussianBracket_bounds d v V hb n z).1]
    exact (planarGaussianBracket_bounds d v V hb n z).2)

/-- The compensated projections are genuine martingales of the same
constructed trajectory law. They start at zero, not at the initial coordinate. -/
theorem planarGaussianCompensated_martingale (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hV : ∀k,0≤V k) (hb : ∀k z,(d k).projectedVariance v z≤V k) :
    Martingale (planarGaussianCompensated d v)
      (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have hi (n : ℕ):= (planarGaussianCompensated_memLp_four d μ₀ v V hV hb n).integrable (by norm_num)
  apply martingale_nat (planarGaussianCompensated_adapted d v) hi
  intro n
  have hx:=(planarGaussianInnovation_fourth d μ₀ v n (V n) (hV n) (hb n)).1.integrable (by norm_num)
  have he : planarGaussianCompensated d v (n+1)=planarGaussianCompensated d v n+
      planarGaussianInnovation d v n := by
    funext z; simp only [planarGaussianCompensated,Finset.sum_range_succ,Pi.add_apply]
  rw [he]
  have hc:=condExp_add (hi n) hx (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
  rw [condExp_of_stronglyMeasurable (piLE.le n) (planarGaussianCompensated_adapted d v n) (hi n)] at hc
  have hz:=planarGaussianInnovation_condExp_zero d μ₀ v n (V n) (hV n) (hb n)
  exact (hc.trans (by filter_upwards [hz] with z hz; simp only [Pi.add_apply,hz,add_zero])).symm

end
end LSV
