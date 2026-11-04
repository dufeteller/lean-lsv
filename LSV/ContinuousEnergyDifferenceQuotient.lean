import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Integrating a time difference leaves only the two endpoint strips.
The identity holds for either sign of the shift and needs no derivative of E. -/
theorem continuous_integrated_time_difference
    (E : ℝ → ℝ) (hE : Continuous E) (a b h : ℝ) :
    (∫ s in a..b,E (s+h)-E s)=
      (∫ s in b..b+h,E s)-(∫ s in a..a+h,E s) := by
  rw [intervalIntegral.integral_sub (μ:=volume) (f:=fun s => E (s+h)) (g:=E)
    ((hE.comp (continuous_id.add continuous_const)).intervalIntegrable a b)
    (hE.intervalIntegrable a b),intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (hE.intervalIntegrable (a+h) (b+h)) (hE.intervalIntegrable a b)
    (hE.intervalIntegrable (a+h) a)

/-- The averaged forward time difference recovers the energy increment.
Only continuity of E is used; there is no energy derivative premise. -/
theorem continuous_integrated_time_quotient_tendsto
    (E : ℝ → ℝ) (hE : Continuous E) (a b : ℝ) :
    Tendsto (fun h : ℝ => (∫ s in a..b,E (s+h)-E s)/h)
      (𝓝[>] 0) (𝓝 (E b-E a)) := by
  have hd (c : ℝ) : HasDerivAt (fun u => ∫ s in c..u,E s) (E c) c :=
    intervalIntegral.integral_hasDerivAt_right (hE.intervalIntegrable c c)
      hE.aestronglyMeasurable.stronglyMeasurableAtFilter hE.continuousAt
  have hl (c : ℝ) : Tendsto (fun h : ℝ => h⁻¹*(∫ s in c..c+h,E s))
      (𝓝[>] 0) (𝓝 (E c)) := by
    simpa only [intervalIntegral.integral_same,sub_zero,smul_eq_mul] using
      (hd c).tendsto_slope_zero_right
  have hh := (hl b).sub (hl a)
  simpa only [continuous_integrated_time_difference E hE a b,div_eq_mul_inv,
    mul_sub,mul_comm] using hh

/-- A triangular moving average of a continuous two-time pairing converges
to its diagonal value. Rescaling to a fixed interval avoids any premise on
uniform bounds for the shrinking averages. -/
theorem continuous_triangular_average_tendsto
    (H : ℝ × ℝ → ℝ) (hH : Continuous H) :
    Tendsto (fun h : ℝ => (∫ s in 0..h,H (s,h))/h)
      (𝓝[>] 0) (𝓝 (H (0,0))) := by
  have hc : Continuous (fun h : ℝ => ∫ u in (0:ℝ)..1,H (h*u,h)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f:=fun h u : ℝ => H (h*u,h)) (by fun_prop) 0 1
  have hl := hc.continuousAt.tendsto.mono_left
    (show 𝓝[>] (0:ℝ)≤𝓝 0 from nhdsWithin_le_nhds)
  have he : (fun h : ℝ => (∫ s in 0..h,H (s,h))/h)=ᶠ[𝓝[>] 0]
      (fun h : ℝ => ∫ u in (0:ℝ)..1,H (h*u,h)) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hn : h≠0 := ne_of_gt (show 0<h from hh)
    have hi := intervalIntegral.integral_comp_mul_left
      (f:=fun s : ℝ => H (s,h)) (a:=0) (b:=1) (c:=h) hn
    simpa only [mul_zero,mul_one,smul_eq_mul,div_eq_mul_inv,mul_comm] using hi.symm
  apply (tendsto_congr' he).mpr
  simpa only [zero_mul,intervalIntegral.integral_const,sub_zero,one_smul] using hl

/-- The two translated pairings in the symmetric energy difference both
converge to the same diagonal source. -/
theorem continuous_symmetric_average_tendsto
    (H : ℝ × ℝ → ℝ) (hH : Continuous H) :
    Tendsto (fun h : ℝ => (∫ s in 0..h,H (s,h)+H (s,0))/h)
      (𝓝[>] 0) (𝓝 (2*H (0,0))) := by
  have hh := continuous_triangular_average_tendsto
    (fun p : ℝ × ℝ => H p+H (p.1,0)) (hH.add (hH.comp (continuous_fst.prodMk continuous_const)))
  simpa only [two_mul] using hh

end
end LSV
