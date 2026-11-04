import LSV.LocalizedVariableBracketEnergyIdentification

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- Positivity of a two-dimensional bracket matrix controls the mixed
energy by the two diagonal energies, including zero diagonal entries. -/
theorem cross_energy_young (u v θ η c:ℝ) (hθ:0≤θ) (hη:0≤η) (hc:c^2≤θ*η) :
    |u*v*c|≤((u^2*θ)+(v^2*η))/2 := by
  have h1:=mul_le_mul_of_nonneg_left hc (sq_nonneg (u*v))
  have h2:=sq_nonneg (u^2*θ-v^2*η)
  have h3:=sq_abs (u*v*c)
  have hn:0≤u^2*θ+v^2*η:=add_nonneg (mul_nonneg (sq_nonneg _) hθ) (mul_nonneg (sq_nonneg _) hη)
  nlinarith [abs_nonneg (u*v*c)]

/-- Integrability of the actual signed mixed energy follows from the two
finite diagonal energies; no separate mixed-energy hypothesis is added. -/
theorem mixed_weighted_energy_integrable
    {X:Type*} [MeasurableSpace X] (μ:Measure X) (F G θ η c:X→ℝ)
    (hF:Measurable F) (hG:Measurable G) (hc:Measurable c)
    (hiF:Integrable (fun x=>(F x)^2*θ x) μ)
    (hiG:Integrable (fun x=>(G x)^2*η x) μ)
    (hpos:∀ᵐx∂μ,0≤θ x ∧ 0≤η x ∧ (c x)^2≤θ x*η x) :
    Integrable (fun x=>F x*G x*c x) μ ∧
      (∫x,|F x*G x*c x| ∂μ)≤((∫x,(F x)^2*θ x ∂μ)+(∫x,(G x)^2*η x ∂μ))/2 := by
  have hb:∀ᵐx∂μ,‖F x*G x*c x‖≤((F x)^2*θ x+(G x)^2*η x)/2 := by
    filter_upwards [hpos] with x hx
    exact cross_energy_young _ _ _ _ _ hx.1 hx.2.1 hx.2.2
  have hi:Integrable (fun x=>F x*G x*c x) μ:=
    ((hiF.add hiG).div_const 2).mono' ((hF.mul hG).mul hc).aestronglyMeasurable hb
  refine ⟨hi,?_⟩
  have hle:=integral_mono_ae hi.abs ((hiF.add hiG).div_const 2) hb
  simpa only [integral_div,integral_add hiF hiG,Pi.add_apply] using hle

/-- The mixed energies of simultaneous clips converge in L¹ for any
integrable signed mixed energy. Applied after `mixed_weighted_energy_integrable`,
this requires only the two finite diagonal budgets. -/
theorem clip_weighted_primitive_product_L1
    {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ]
    (ν:Measure ℝ) [SFinite ν] (F G c:ℝ→Ω→ℝ)
    (hF:Measurable (fun w:ℝ×Ω=>F w.1 w.2))
    (hG:Measurable (fun w:ℝ×Ω=>G w.1 w.2))
    (hc:Measurable (fun w:ℝ×Ω=>c w.1 w.2))
    (hi:Integrable (fun w:Ω×ℝ=>F w.2 w.1*G w.2 w.1*c w.2 w.1) (μ.prod ν)) :
    Tendsto (fun n:ℕ=>∫ω,|(∫s,clip (n+1:ℝ) (F s ω)*clip (n+1:ℝ) (G s ω)*c s ω ∂ν)-
      (∫s,F s ω*G s ω*c s ω ∂ν)| ∂μ) atTop (𝓝 0) := by
  let P:=fun n:ℕ=>fun w:Ω×ℝ=>clip (n+1:ℝ) (F w.2 w.1)*clip (n+1:ℝ) (G w.2 w.1)*c w.2 w.1
  let Q:=fun w:Ω×ℝ=>F w.2 w.1*G w.2 w.1*c w.2 w.1
  have hPm n:Measurable (P n):=
    (((continuous_clip (n+1:ℝ)).measurable.comp (hF.comp measurable_swap)).mul
      ((continuous_clip (n+1:ℝ)).measurable.comp (hG.comp measurable_swap))).mul (hc.comp measurable_swap)
  have hQm:Measurable Q:=((hF.mul hG).mul hc).comp measurable_swap
  have hb (n:ℕ) (w:Ω×ℝ):‖P n w‖≤|Q w| := by
    dsimp only [P,Q]
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact mul_le_mul (clip_abs_le_self _ _ (by positivity))
      (clip_abs_le_self _ _ (by positivity)) (abs_nonneg _) (abs_nonneg _)
  have hPi n:Integrable (P n) (μ.prod ν):=hi.abs.mono' (hPm n).aestronglyMeasurable (ae_of_all _ (hb n))
  let E:=fun n w=>|P n w-Q w|
  have hEm n:Measurable (E n):=((hPm n).sub hQm).norm
  have hEi n:Integrable (E n) (μ.prod ν):=((hPi n).sub hi).abs
  have hdom (n:ℕ) (w:Ω×ℝ):‖E n w‖≤2*|Q w| := by
    change |(|P n w-Q w|)|≤_
    rw [abs_abs]
    have hp:=hb n w
    rw [Real.norm_eq_abs] at hp
    exact (abs_sub _ _).trans (by linarith)
  have hl:∀ᵐw∂μ.prod ν,Tendsto (fun n=>E n w) atTop (𝓝 0) := by
    apply ae_of_all
    intro w
    obtain ⟨N,hN⟩:=exists_nat_gt (max |F w.2 w.1| |G w.2 w.1|)
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnn:(N:ℝ)≤n:=by exact_mod_cast hn
    dsimp only [E,P,Q]
    rw [clip_eq _ _ (by linarith [le_max_left |F w.2 w.1| |G w.2 w.1|]),
      clip_eq _ _ (by linarith [le_max_right |F w.2 w.1| |G w.2 w.1|]),sub_self,abs_zero]
  have hlim:=tendsto_integral_of_dominated_convergence (μ:=μ.prod ν)
    (F:=E) (f:=fun _=>(0:ℝ)) (fun w=>2*|Q w|)
    (fun n=>(hEm n).aestronglyMeasurable) (hi.abs.const_mul 2) (fun n=>ae_of_all _ (hdom n)) hl
  simp only [integral_zero] at hlim
  apply squeeze_zero (fun _=>integral_nonneg (fun _=>abs_nonneg _)) _ hlim
  intro n
  rw [integral_prod _ (hEi n)]
  apply integral_mono_ae ((hPi n).integral_prod_left.sub hi.integral_prod_left).abs (hEi n).integral_prod_left
  filter_upwards [(hPi n).prod_right_ae,hi.prod_right_ae] with ω hp hq
  change |(∫s,P n (ω,s) ∂ν)-(∫s,Q (ω,s) ∂ν)|≤_
  rw [←integral_sub hp hq]
  simpa only [Real.norm_eq_abs,E] using
    (norm_integral_le_integral_norm (fun s=>P n (ω,s)-Q (ω,s)) (μ:=ν))

end
end LSV
