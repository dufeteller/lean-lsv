import LSV.LocalizedCompensatorLimit
import LSV.LocalizedVariableBracketIsometry

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Products of two independently converging L² sequences converge in L¹;
no fourth moments and no independence assumption are needed. -/
theorem L2_limits_product_L1 {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) (X Y:ℕ→Ω→ℝ) (U V:Ω→ℝ)
    (hX:∀n,MemLp (X n) 2 μ) (hY:∀n,MemLp (Y n) 2 μ)
    (hU:MemLp U 2 μ) (hV:MemLp V 2 μ)
    (heX:Tendsto (fun n=>∫ω,(X n ω-U ω)^2 ∂μ) atTop (𝓝 0))
    (heY:Tendsto (fun n=>∫ω,(Y n ω-V ω)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω,|X n ω*Y n ω-U ω*V ω| ∂μ) atTop (𝓝 0) := by
  have hYL:=integral_square_tendsto_of_L2 μ Y V hY hV heY
  have hlim:=((heX.sqrt).mul hYL.sqrt).add
    ((heY.sqrt).const_mul (Real.sqrt (∫ω,(U ω)^2 ∂μ)))
  simp only [Real.sqrt_zero,zero_mul,mul_zero,zero_add] at hlim
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hlim
  intro n
  have hi:Integrable (fun ω=>(X n ω-U ω)*Y n ω) μ:=((hX n).sub hU).integrable_mul (hY n)
  have hj:Integrable (fun ω=>U ω*(Y n ω-V ω)) μ:=hU.integrable_mul ((hY n).sub hV)
  have hb : (∫ω,|X n ω*Y n ω-U ω*V ω| ∂μ)≤
      (∫ω,|(X n ω-U ω)*Y n ω| ∂μ)+(∫ω,|U ω*(Y n ω-V ω)| ∂μ) := by
    rw [←integral_add hi.abs hj.abs]
    apply integral_mono (((hX n).integrable_mul (hY n)).sub (hU.integrable_mul hV)).abs
      (hi.abs.add hj.abs)
    intro ω
    change |X n ω*Y n ω-U ω*V ω|≤|(X n ω-U ω)*Y n ω|+|U ω*(Y n ω-V ω)|
    convert abs_add_le ((X n ω-U ω)*Y n ω) (U ω*(Y n ω-V ω)) using 1 <;> congr 1 <;> ring
  apply hb.trans
  simpa only [abs_mul] using add_le_add
    (integral_abs_mul_le_sqrt μ (fun ω=>X n ω-U ω) (Y n) ((hX n).sub hU) (hY n))
    (integral_abs_mul_le_sqrt μ U (fun ω=>Y n ω-V ω) hU ((hY n).sub hV))

/-- Passage of the mixed martingale identity to the same two L² limits.
An adapted representative of the limiting compensator is constructed from
L¹ convergence instead of being postulated. -/
theorem exists_cross_compensator_of_L2_L1_limit
    {Ω ι:Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ:Measure Ω) [IsProbabilityMeasure μ]
    (ℱ:Filtration ι (inferInstance:MeasurableSpace Ω))
    (X Y B:ℕ→ι→Ω→ℝ)
    (hX:∀n t,MemLp (X n t) 2 μ) (hY:∀n t,MemLp (Y n t) 2 μ)
    (hB:∀n t,Integrable (B n t) μ)
    (hQ:∀n,Martingale (fun t ω=>X n t ω*Y n t ω-B n t ω) ℱ μ)
    (J K A:ι→Ω→ℝ) (hJa:StronglyAdapted ℱ J) (hKa:StronglyAdapted ℱ K)
    (hJ:∀t,MemLp (J t) 2 μ) (hK:∀t,MemLp (K t) 2 μ) (hA:∀t,Integrable (A t) μ)
    (heX:∀t,Tendsto (fun n=>∫ω,(X n t ω-J t ω)^2 ∂μ) atTop (𝓝 0))
    (heY:∀t,Tendsto (fun n=>∫ω,(Y n t ω-K t ω)^2 ∂μ) atTop (𝓝 0))
    (heB:∀t,Tendsto (fun n=>∫ω,|B n t ω-A t ω| ∂μ) atTop (𝓝 0)) :
    ∃Q:ι→Ω→ℝ,StronglyAdapted ℱ Q ∧ (∀t,Integrable (Q t) μ) ∧
      (∀t,Q t=ᵐ[μ] A t) ∧ Martingale (fun t ω=>J t ω*K t ω-Q t ω) ℱ μ := by
  have hlim (t:ι):Tendsto (fun n=>∫ω,‖(X n t ω*Y n t ω-B n t ω)-(J t ω*K t ω-A t ω)‖ ∂μ)
      atTop (𝓝 0) := by
    have hp:=L2_limits_product_L1 μ (fun n=>X n t) (fun n=>Y n t) (J t) (K t)
      (fun n=>hX n t) (fun n=>hY n t) (hJ t) (hK t) (heX t) (heY t)
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _
      (by simpa only [zero_add] using hp.add (heB t))
    intro n
    have hi:Integrable (fun ω=>X n t ω*Y n t ω-J t ω*K t ω) μ:=
      ((hX n t).integrable_mul (hY n t)).sub ((hJ t).integrable_mul (hK t))
    have hj:Integrable (fun ω=>B n t ω-A t ω) μ:=(hB n t).sub (hA t)
    rw [←integral_add hi.abs hj.abs]
    apply integral_mono
      ((((hX n t).integrable_mul (hY n t)).sub (hB n t)).sub
        (((hJ t).integrable_mul (hK t)).sub (hA t))).norm (hi.abs.add hj.abs)
    intro ω
    change ‖(X n t ω*Y n t ω-B n t ω)-(J t ω*K t ω-A t ω)‖≤
      |X n t ω*Y n t ω-J t ω*K t ω|+|B n t ω-A t ω|
    rw [Real.norm_eq_abs]
    convert abs_sub (X n t ω*Y n t ω-J t ω*K t ω) (B n t ω-A t ω) using 1 <;> congr 1 <;> ring
  obtain ⟨R,hRM,hRA,-⟩:=martingale_representative_of_L1_limit μ ℱ
    (fun n t ω=>X n t ω*Y n t ω-B n t ω) hQ (fun t ω=>J t ω*K t ω-A t ω)
    (fun t=>((hJ t).integrable_mul (hK t)).sub (hA t)) hlim
  refine ⟨(fun t ω=>J t ω*K t ω-R t ω),
    (fun t=>(hJa t).mul (hKa t) |>.sub (hRM.stronglyMeasurable t)),
    (fun t=>((hJ t).integrable_mul (hK t)).sub (hRM.integrable t)),?_,?_⟩
  · intro t
    filter_upwards [hRA t] with ω hω
    linarith
  · convert hRM using 1
    funext t ω
    ring

end
end LSV
