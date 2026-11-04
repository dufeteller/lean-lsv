import LSV.PlanarGaussianCompensated
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace LSV
noncomputable section

/-- An L2 conditional square calculation. Only increments need moments;
there is no integrability requirement on an underlying position process. -/
theorem conditional_square_increment_compensated {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (m : MeasurableSpace Ω) (hm : m≤m₀)
    (M X B V : Ω→ℝ) (hM : StronglyMeasurable[m] M)
    (hB : StronglyMeasurable[m] B) (hV : StronglyMeasurable[m] V)
    (hM2 : MemLp M 2 μ) (hX2 : MemLp X 2 μ)
    (hBi : Integrable B μ) (hVi : Integrable V μ)
    (hz : condExp m μ X=ᵐ[μ] (fun _=>0))
    (hsq : condExp m μ (fun z=>(X z)^2)=ᵐ[μ] V) :
    condExp m μ (fun z=>(M z+X z)^2-(B z+V z))=ᵐ[μ]
      (fun z=>(M z)^2-B z) := by
  let Q:Ω→ℝ:=fun z=>(M z)^2-B z
  let Y:Ω→ℝ:=fun z=>(2*M z)*X z
  let R:Ω→ℝ:=fun z=>(X z)^2-V z
  have hiQ:Integrable Q μ:=hM2.integrable_sq.sub hBi
  have hiY:Integrable Y μ:=(hM2.const_mul 2).integrable_mul hX2
  have hiR:Integrable R μ:=hX2.integrable_sq.sub hVi
  have hcY:=condExp_mul_of_stronglyMeasurable_left (hM.const_mul 2) hiY
    (hX2.integrable (by norm_num))
  have hzY:condExp m μ Y=ᵐ[μ] (fun _=>0):=by
    filter_upwards [hcY,hz] with z hc hz
    change condExp m μ Y z=(2*M z)*condExp m μ X z at hc
    rw [hc,hz,mul_zero]
  have hcR:=condExp_sub hX2.integrable_sq hVi m
  rw [condExp_of_stronglyMeasurable hm hV hVi] at hcR
  have hzR:condExp m μ R=ᵐ[μ] (fun _=>0):=by
    filter_upwards [hcR,hsq] with z hc hs
    change condExp m μ R z=condExp m μ (fun z=>(X z)^2) z-V z at hc
    rw [hc,hs,sub_self]
  have hcQ:condExp m μ Q=Q:=condExp_of_stronglyMeasurable hm ((hM.pow 2).sub hB) hiQ
  have he:(fun z=>(M z+X z)^2-(B z+V z))=(Q+Y)+R:=by
    funext z
    simp only [Q,Y,R,Pi.add_apply]
    ring
  rw [he]
  have hh:=condExp_add (hiQ.add hiY) hiR m
  have hq:=condExp_add hiQ hiY m
  rw [hcQ] at hq
  filter_upwards [hh,hq,hzY,hzR] with z hh hq hzy hzr
  change condExp m μ (Q+Y+R) z=condExp m μ (Q+Y) z+condExp m μ R z at hh
  change condExp m μ (Q+Y) z=Q z+condExp m μ Y z at hq
  rw [hh,hq,hzy,hzr,add_zero,add_zero]

def planarGaussianSquareCompensated (d : ℕ→PlanarGaussianStep) (v : ℝ×ℝ)
    (n : ℕ) (z : ℕ→ℝ×ℝ) : ℝ :=
  (planarGaussianCompensated d v n z)^2-planarGaussianBracket d v n z

/-- The predictable quadratic compensator is the sum of the actual
transition variances. Both martingales refer to the same constructed law. -/
theorem planarGaussianSquareCompensated_martingale (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hV : ∀k,0≤V k) (hb : ∀k z,(d k).projectedVariance v z≤V k) :
    Martingale (planarGaussianSquareCompensated d v)
      (piLE (X:=fun _ : ℕ=>ℝ×ℝ)) (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) := by
  let P:Measure (ℕ→ℝ×ℝ):=(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ))
  have hM2 (n : ℕ):MemLp (planarGaussianCompensated d v n) 2 P:=
    (planarGaussianCompensated_memLp_four d μ₀ v V hV hb n).mono_exponent (by norm_num)
  have hBi (n : ℕ):Integrable (planarGaussianBracket d v n) P:=
    planarGaussianBracket_integrable d μ₀ v V hb n
  have hi (n : ℕ):Integrable (planarGaussianSquareCompensated d v n) P:=
    (hM2 n).integrable_sq.sub (hBi n)
  have ha : StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ×ℝ))
      (planarGaussianSquareCompensated d v):=fun n=>
    ((planarGaussianCompensated_adapted d v n).pow 2).sub (planarGaussianBracket_adapted d v n)
  apply martingale_nat ha hi
  intro n
  have hx2:MemLp (planarGaussianInnovation d v n) 2 P:=
    (planarGaussianInnovation_fourth d μ₀ v n (V n) (hV n) (hb n)).1.mono_exponent (by norm_num)
  have hv : StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ×ℝ) n]
      (fun z : ℕ→ℝ×ℝ=>(d n).projectedVariance v (z n)):=
    (((d n).projectedVariance_measurable v).comp
      (planarGaussian_eval_measurable_past n n le_rfl)).stronglyMeasurable
  have hvi:Integrable (fun z : ℕ→ℝ×ℝ=>(d n).projectedVariance v (z n)) P:=by
    apply (integrable_const (V n)).mono' (hv.mono (piLE.le n)).aestronglyMeasurable
    exact ae_of_all _ (fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg ((d n).projectedVariance_nonneg v (z n))]
      exact hb n (z n))
  have hc:=conditional_square_increment_compensated P (piLE (X:=fun _ : ℕ=>ℝ×ℝ) n)
    (piLE.le n) (planarGaussianCompensated d v n) (planarGaussianInnovation d v n)
    (planarGaussianBracket d v n) (fun z=>(d n).projectedVariance v (z n))
    (planarGaussianCompensated_adapted d v n) (planarGaussianBracket_adapted d v n) hv
    (hM2 n) hx2 (hBi n) hvi
    (planarGaussianInnovation_condExp_zero d μ₀ v n (V n) (hV n) (hb n))
    (planarGaussianInnovation_condExp_square d μ₀ v n (V n) (hV n) (hb n))
  have he : planarGaussianSquareCompensated d v (n+1)=
      (fun z=>(planarGaussianCompensated d v n z+planarGaussianInnovation d v n z)^2-
        (planarGaussianBracket d v n z+(d n).projectedVariance v (z n))) := by
    funext z
    simp only [planarGaussianSquareCompensated,planarGaussianCompensated,planarGaussianBracket,
      Finset.sum_range_succ]
  rw [he]
  exact hc.symm

/-- The second moment equals the expected bracket, with a budget independent
of the initial location and its moments. -/
theorem planarGaussianCompensated_second_moment (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ)
    (V : ℕ→ℝ) (hV : ∀k,0≤V k) (hb : ∀k z,(d k).projectedVariance v z≤V k) (n : ℕ) :
    (∫z,(planarGaussianCompensated d v n z)^2
      ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)))=
        ∫z,planarGaussianBracket d v n z ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)) ∧
    (∫z,(planarGaussianCompensated d v n z)^2
      ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)))≤∑k∈Finset.range n,V k := by
  have hc:=(planarGaussianSquareCompensated_martingale d μ₀ v V hV hb).condExp_ae_eq (Nat.zero_le n)
  have he:=integral_congr_ae hc
  rw [integral_condExp (piLE.le 0)] at he
  have hz : planarGaussianSquareCompensated d v 0=(fun _=>0):=by
    funext z; simp [planarGaussianSquareCompensated,planarGaussianCompensated,planarGaussianBracket]
  rw [hz,integral_zero] at he
  change (∫z,(planarGaussianCompensated d v n z)^2-planarGaussianBracket d v n z
    ∂(planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)))=0 at he
  have h2:MemLp (planarGaussianCompensated d v n) 2
      (planarGaussianTrajectoryLaw d μ₀:Measure (ℕ→ℝ×ℝ)):=
    (planarGaussianCompensated_memLp_four d μ₀ v V hV hb n).mono_exponent (by norm_num)
  rw [integral_sub h2.integrable_sq (planarGaussianBracket_integrable d μ₀ v V hb n),sub_eq_zero] at he
  refine ⟨he,?_⟩
  rw [he]
  have hh:=integral_mono (planarGaussianBracket_integrable d μ₀ v V hb n)
    (integrable_const (∑k∈Finset.range n,V k))
    (fun z=>(planarGaussianBracket_bounds d v V hb n z).2)
  simpa using hh

end
end LSV
