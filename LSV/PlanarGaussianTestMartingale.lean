import LSV.PlanarEulerMartingaleTests
import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

def planarGaussianTestMean (d : PlanarGaussianStep) (φ : ℝ×ℝ→ℝ) (z : ℝ×ℝ) : ℝ :=
  ∫y,φ y ∂d.kernel z

theorem planarGaussianTestMean_measurable (d : PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) : Measurable (planarGaussianTestMean d φ) :=
  (hφ.stronglyMeasurable.integral_kernel (κ:=d.kernel)).measurable

theorem planarGaussianTestMean_bound (d : PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (B : ℝ) (hb : ∀z,‖φ z‖≤B) (z : ℝ×ℝ) :
    ‖planarGaussianTestMean d φ z‖≤B := by
  simpa only [planarGaussianTestMean,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=d.kernel z) (ae_of_all _ hb)

def planarGaussianTestInnovation (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  φ (z (n+1))-planarGaussianTestMean (d n) φ (z n)

theorem planarGaussianTestInnovation_measurable_past (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) (k n : ℕ) (hkn : k+1≤n) :
    Measurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n] (planarGaussianTestInnovation d φ k) :=
  (hφ.comp (planarGaussian_eval_measurable_past (k+1) n hkn)).sub
    ((planarGaussianTestMean_measurable (d k) φ hφ).comp
      (planarGaussian_eval_measurable_past k n (by omega)))

theorem planarGaussianTestInnovation_integrable (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (B : ℝ) (hb : ∀z,‖φ z‖≤B) (n : ℕ) :
    Integrable (planarGaussianTestInnovation d φ n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  apply (integrable_const (B+B)).mono'
    (((planarGaussianTestInnovation_measurable_past d φ hφ n (n+1) le_rfl).mono
      (piLE.le (n+1)) le_rfl).aestronglyMeasurable)
  exact ae_of_all _ (fun z=>(norm_sub_le _ _).trans
    (add_le_add (hb (z (n+1))) (planarGaussianTestMean_bound (d n) φ B hb (z n))))

/-- The true conditional transition formula proves zero conditional mean
for the bounded-test innovation. No transition property is assumed. -/
theorem planarGaussianTestInnovation_condExp_zero (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (B : ℝ) (hb : ∀z,‖φ z‖≤B) (n : ℕ) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
      (planarGaussianTestInnovation d φ n)
      =ᵐ[(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))] (fun _=>0) := by
  let P:Measure (ℕ→ℝ×ℝ):=(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
  have hn : Integrable (fun z : ℕ→ℝ×ℝ=>φ (z (n+1))) P :=
    (integrable_const B).mono' (hφ.comp (measurable_pi_apply (n+1))).aestronglyMeasurable
      (ae_of_all _ (fun z=>hb (z (n+1))))
  have hm : StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n]
      (fun z : ℕ→ℝ×ℝ=>planarGaussianTestMean (d n) φ (z n)) :=
    ((planarGaussianTestMean_measurable (d n) φ hφ).comp
      (planarGaussian_eval_measurable_past n n le_rfl)).stronglyMeasurable
  have hmi : Integrable (fun z : ℕ→ℝ×ℝ=>planarGaussianTestMean (d n) φ (z n)) P :=
    (integrable_const B).mono' (hm.mono (piLE.le n)).aestronglyMeasurable
      (ae_of_all _ (fun z=>planarGaussianTestMean_bound (d n) φ B hb (z n)))
  have hh:=planarGaussian_condExp_next d μ₀ n (fun zy=>φ zy.2)
    (hφ.comp measurable_snd) hn
  have he:=condExp_sub hn hmi (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
  rw [condExp_of_stronglyMeasurable (piLE.le n) hm hmi] at he
  change condExp _ P (fun z=>φ (z (n+1))-planarGaussianTestMean (d n) φ (z n))=ᵐ[P]_ at he
  refine he.trans ?_
  filter_upwards [hh] with z hz
  change _-planarGaussianTestMean (d n) φ (z n)=0
  rw [hz]
  exact sub_self _

def planarGaussianTestCompensated (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  ∑k∈Finset.range n,planarGaussianTestInnovation d φ k z

theorem planarGaussianTestCompensated_adapted (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianTestCompensated d φ) := by
  intro n
  apply Measurable.stronglyMeasurable
  unfold planarGaussianTestCompensated
  exact Finset.measurable_sum _ (fun k hk=>planarGaussianTestInnovation_measurable_past d φ hφ k n
    (by simpa using Finset.mem_range.mp hk))

theorem planarGaussianTestCompensated_integrable (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (B : ℝ) (hb : ∀z,‖φ z‖≤B) (n : ℕ) :
    Integrable (planarGaussianTestCompensated d φ n)
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) :=
  integrable_finsetSum _ (fun k _=>planarGaussianTestInnovation_integrable d μ₀ φ hφ B hb k)

/-- The compensated bounded test is a genuine martingale for the actual
Gaussian chain, under any initial probability, without moment assumptions. -/
theorem planarGaussianTestCompensated_martingale (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (B : ℝ) (hb : ∀z,‖φ z‖≤B) :
    Martingale (planarGaussianTestCompensated d φ)
      (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  have hi:=planarGaussianTestCompensated_integrable d μ₀ φ hφ B hb
  apply martingale_nat (planarGaussianTestCompensated_adapted d φ hφ) hi
  intro n
  have hx:=planarGaussianTestInnovation_integrable d μ₀ φ hφ B hb n
  have he : planarGaussianTestCompensated d φ (n+1)=planarGaussianTestCompensated d φ n+
      planarGaussianTestInnovation d φ n := by
    funext z
    simp only [planarGaussianTestCompensated,Finset.sum_range_succ,Pi.add_apply]
  rw [he]
  have hc:=condExp_add (hi n) hx (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
  rw [condExp_of_stronglyMeasurable (piLE.le n) (planarGaussianTestCompensated_adapted d φ hφ n) (hi n)] at hc
  have hz:=planarGaussianTestInnovation_condExp_zero d μ₀ φ hφ B hb n
  exact (hc.trans (by filter_upwards [hz] with z hz; simp only [Pi.add_apply,hz,add_zero])).symm

theorem planarGaussianTestCompensated_eq (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (n : ℕ) (z : ℕ→ℝ×ℝ) :
    planarGaussianTestCompensated d φ n z=φ (z n)-φ (z 0)-
      ∑k∈Finset.range n,(planarGaussianTestMean (d k) φ (z k)-φ (z k)) := by
  have he (k : ℕ) : planarGaussianTestInnovation d φ k z=
      (φ (z (k+1))-φ (z k))-(planarGaussianTestMean (d k) φ (z k)-φ (z k)) := by
    unfold planarGaussianTestInnovation
    ring
  simp only [planarGaussianTestCompensated,he]
  rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun k=>φ (z k)) n]

theorem planarGaussianTestCompensated_increment (d : ℕ→PlanarGaussianStep)
    (φ : ℝ×ℝ→ℝ) (m n : ℕ) (hmn : m≤n) (z : ℕ→ℝ×ℝ) :
    planarGaussianTestCompensated d φ n z-planarGaussianTestCompensated d φ m z=
      φ (z n)-φ (z m)-∑k∈Finset.Ico m n,(planarGaussianTestMean (d k) φ (z k)-φ (z k)) := by
  rw [planarGaussianTestCompensated_eq,planarGaussianTestCompensated_eq,
    Finset.sum_Ico_eq_sub _ hmn]
  ring

/-- A bounded past observable can multiply the exact Dynkin identity of
the actual chain. The test compensator is the true transition integral. -/
theorem planarGaussian_test_past_identity (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ)
    (B : ℝ) (hb : ∀z,‖φ z‖≤B) (m n : ℕ) (hmn : m≤n)
    (F : (ℕ→ℝ×ℝ)→ℝ) (hF : StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) m] F)
    (A : ℝ) (hA : ∀z,|F z|≤A) :
    (∫z,F z*(φ (z n)-φ (z m)-
      ∑k∈Finset.Ico m n,(planarGaussianTestMean (d k) φ (z k)-φ (z k)))
      ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)))=0 := by
  have he:=martingale_integral_mul_past _ _ _
    (planarGaussianTestCompensated_martingale d μ₀ φ hφ B hb) m n hmn F hF A hA
  simpa only [planarGaussianTestCompensated_increment d φ m n hmn] using he

namespace PlanarCoefficientField

/-- Exact tested Dynkin identity for the time-integrated Euler chain,
with a continuous-path past observable evaluated on its actual interpolant. -/
theorem euler_generator_kernel_past_identity (d : PlanarCoefficientField)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (φ : ℝ×ℝ→ℝ) (hφ : Measurable φ) (B : ℝ) (hb : ∀z,‖φ z‖≤B)
    (T : ℝ) (N m n : ℕ) (hmn : m≤n) (s : ℝ) (hs : s≤(m:ℝ)*h)
    (F : C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (hp : PlanarPathPast s F) :
    (∫z,F (planarPolygonalPath T N h z)*(φ (z n)-φ (z m)-
      ∑k∈Finset.Ico m n,((∫y,φ y ∂(d.eulerStep ((k:ℝ)*h) h).kernel (z k))-φ (z k)))
      ∂(d.eulerTrajectoryLaw h μ₀:Measure (ℕ→ℝ×ℝ)))=0 := by
  exact planarGaussian_test_past_identity (fun k=>d.eulerStep ((k:ℝ)*h) h) μ₀ φ hφ B hb m n hmn
    (fun z=>F (planarPolygonalPath T N h z))
    (planarPolygonal_past_observable T N m h hh s hs F F.continuous.measurable hp)
    ‖F‖ (fun z=>F.norm_coe_le_norm _)

end PlanarCoefficientField
end
end LSV
