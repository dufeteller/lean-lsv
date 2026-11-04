import LSV.LocalizedMartingaleL1
import LSV.LocalizedItoCovariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Cumulative energies converge in L1 on every deterministic prefix when
integrands converge in L2 on the full time-law product. -/
theorem timeLaw_primitive_square_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (T t : ℝ) (ht : t≤T)
    (Fn : ℕ → ℝ → Ω → ℝ) (F : ℝ → Ω → ℝ)
    (hFn : ∀n,MemLp (fun w : Ω × ℝ=>Fn n w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (hF : MemLp (fun w : Ω × ℝ=>F w.2 w.1) 2 (μ.prod (volume.restrict (Ioc 0 T))))
    (he : Tendsto (fun n=>∫w : Ω × ℝ,(Fn n w.2 w.1-F w.2 w.1)^2
      ∂μ.prod (volume.restrict (Ioc 0 T))) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ω,|(∫s in Ioc 0 t,(Fn n s ω)^2)-(∫s in Ioc 0 t,(F s ω)^2)| ∂μ)
      atTop (𝓝 0) := by
  have hn n:=timeLaw_memLp_prefix μ T t ht (Fn n) (hFn n)
  have hf:=timeLaw_memLp_prefix μ T t ht F hF
  have hs:=L2_limit_squares_L1 (μ.prod (volume.restrict (Ioc 0 t))) _ _ hn hf
    (timeLaw_square_error_prefix μ T t ht Fn F hFn hF he)
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hs
  intro n
  have hi:Integrable (fun w : Ω × ℝ=>|(Fn n w.2 w.1)^2-(F w.2 w.1)^2|)
      (μ.prod (volume.restrict (Ioc 0 t))):=((hn n).integrable_sq.sub hf.integrable_sq).abs
  rw [integral_prod _ hi]
  apply integral_mono_ae ((hn n).integrable_sq.integral_prod_left.sub
    hf.integrable_sq.integral_prod_left).abs hi.integral_prod_left
  filter_upwards [(hn n).integrable_sq.prod_right_ae,hf.integrable_sq.prod_right_ae] with ω hnω hfω
  change |(∫s in Ioc 0 t,(Fn n s ω)^2)-(∫s in Ioc 0 t,(F s ω)^2)|≤_
  rw [← integral_sub hnω hfω]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_integral_norm (fun s : ℝ=>(Fn n s ω)^2-(F s ω)^2)
      (μ:=volume.restrict (Ioc 0 t)))

/-- Passing random compensators to an L2/L1 limit. The adapted version of
the compensator is constructed rather than assumed. This theorem establishes
a quadratic martingale identity, without asserting finite variation of an
arbitrarily selected representative. -/
theorem exists_square_compensator_of_L2_L1_limit
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X B : ℕ → ι → Ω → ℝ)
    (hX2 : ∀n t,MemLp (X n t) 2 μ) (hB : ∀n t,Integrable (B n t) μ)
    (hQ : ∀n,Martingale (fun t ω=>(X n t ω)^2-B n t ω) ℱ μ)
    (J A : ι → Ω → ℝ) (hJa : StronglyAdapted ℱ J)
    (hJ2 : ∀t,MemLp (J t) 2 μ) (hA : ∀t,Integrable (A t) μ)
    (he : ∀t,Tendsto (fun n=>∫ω,(X n t ω-J t ω)^2 ∂μ) atTop (𝓝 0))
    (hBA : ∀t,Tendsto (fun n=>∫ω,|B n t ω-A t ω| ∂μ) atTop (𝓝 0)) :
    ∃Q : ι → Ω → ℝ,StronglyAdapted ℱ Q ∧ (∀t,Integrable (Q t) μ) ∧
      (∀t,Q t=ᵐ[μ] A t) ∧ Martingale (fun t ω=>(J t ω)^2-Q t ω) ℱ μ := by
  have hlim (t : ι) : Tendsto (fun n=>∫ω,‖((X n t ω)^2-B n t ω)-((J t ω)^2-A t ω)‖ ∂μ)
      atTop (𝓝 0) := by
    have hs:=L2_limit_squares_L1 μ (fun n=>X n t) (J t) (fun n=>hX2 n t) (hJ2 t) (he t)
    apply squeeze_zero (fun _=>integral_nonneg (fun _=>norm_nonneg _)) _
      (by simpa only [zero_add] using hs.add (hBA t))
    intro n
    have hadd:=integral_add ((hX2 n t).integrable_sq.sub (hJ2 t).integrable_sq).abs
      ((hB n t).sub (hA t)).abs
    simp only [Pi.add_apply,Pi.sub_apply] at hadd
    rw [← hadd]
    apply integral_mono (((hX2 n t).integrable_sq.sub (hB n t)).sub
      ((hJ2 t).integrable_sq.sub (hA t))).norm
      (((hX2 n t).integrable_sq.sub (hJ2 t).integrable_sq).abs.add
        ((hB n t).sub (hA t)).abs)
    intro ω
    change ‖((X n t ω)^2-B n t ω)-((J t ω)^2-A t ω)‖≤
      |(X n t ω)^2-(J t ω)^2|+|B n t ω-A t ω|
    rw [Real.norm_eq_abs]
    convert abs_sub ((X n t ω)^2-(J t ω)^2) (B n t ω-A t ω) using 1 <;> congr 1 <;> ring
  obtain ⟨R,hRM,hRA,-⟩:=martingale_representative_of_L1_limit μ ℱ
    (fun n t ω=>(X n t ω)^2-B n t ω) hQ (fun t ω=>(J t ω)^2-A t ω)
    (fun t=>(hJ2 t).integrable_sq.sub (hA t)) hlim
  refine ⟨(fun t ω=>(J t ω)^2-R t ω),
    (fun t=>(hJa t).pow 2 |>.sub (hRM.stronglyMeasurable t)),
    (fun t=>(hJ2 t).integrable_sq.sub (hRM.integrable t)),?_,?_⟩
  · intro t
    filter_upwards [hRA t] with ω hω
    linarith
  · convert hRM using 1
    funext t ω
    ring

end
end LSV
