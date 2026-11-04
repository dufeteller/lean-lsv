import LSV.SpaceTimeL2WindowFubini
import LSV.ContinuousEnergyDifferenceQuotient

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Close the energy chain using forward differences and actual L2 time
translations. The increment premise is the polarized primitive identity,
not the desired diagonal energy identity. It is enough for almost every
starting time, as is needed for density slices known only in space-time L2. -/
theorem continuous_energy_chain_of_L2_increments
    (E : ℝ → ℝ) (hE : Continuous E)
    (v w : ℝ × ℝ → ℝ) (hvm : Measurable v) (hwm : Measurable w)
    (hv : MemLp v 2 (volume.prod volume)) (hw : MemLp w 2 (volume.prod volume))
    (a b η : ℝ) (hab : a≤b) (hη : 0<η)
    (hinc : ∀ h : ℝ,0<h → h<η → ∀ᵐ t ∂volume.restrict (Ioc a b),
      E (t+h)-E t=(∫ s in t..t+h,∫ x,v (s,x)*w (t+h,x))+
        ∫ s in t..t+h,∫ x,v (s,x)*w (t,x)) :
    E b-E a=2*∫ t in a..b,∫ x,v (t,x)*w (t,x) := by
  let H := fun z : ℝ × ℝ => ∫ t in Ioc a b,∫ x,v (t+z.1,x)*w (t+z.2,x)
  have hH : Continuous H := spaceTime_L2_shifted_pairing_continuous v w hv hw (Ioc a b)
  have hevent : (fun h : ℝ => (∫ t in a..b,E (t+h)-E t)/h)=ᶠ[𝓝[>] 0]
      (fun h : ℝ => (∫ θ in 0..h,H (θ,h)+H (θ,0))/h) := by
    have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0,h<η :=
      (eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with h hpos hsmall
    have hh : 0<h := hpos
    have h1 := spaceTime_L2_window_data v w hvm hwm hv hw a b h h hab hh.le
    have h0 := spaceTime_L2_window_data v w hvm hwm hv hw a b h 0 hab hh.le
    have hi0 : IntegrableOn (fun t => ∫ s in t..t+h,∫ x,v (s,x)*w (t,x)) (Ioc a b) := by
      simpa only [add_zero] using h0.1
    have hei : (∫ t in a..b,E (t+h)-E t)=
        (∫ t in a..b,∫ s in t..t+h,∫ x,v (s,x)*w (t+h,x))+
        ∫ t in a..b,∫ s in t..t+h,∫ x,v (s,x)*w (t,x) := by
      simp only [intervalIntegral.integral_of_le hab]
      rw [← integral_add h1.1 hi0]
      exact integral_congr_ae (hinc h hh hsmall)
    have he0 : (∫ t in a..b,∫ s in t..t+h,∫ x,v (s,x)*w (t,x))=
        ∫ θ in 0..h,H (θ,0) := by
      simpa only [H,add_zero,intervalIntegral.integral_of_le hab] using h0.2
    have he1 : (∫ t in a..b,∫ s in t..t+h,∫ x,v (s,x)*w (t+h,x))=
        ∫ θ in 0..h,H (θ,h) := by
      simpa only [H,intervalIntegral.integral_of_le hab] using h1.2
    rw [hei,he1,he0,intervalIntegral.integral_add]
    · exact (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 h
    · exact (hH.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 h
  have hlim := (tendsto_congr' hevent).mpr (continuous_symmetric_average_tendsto H hH)
  have heq := tendsto_nhds_unique (continuous_integrated_time_quotient_tendsto E hE a b) hlim
  simpa only [H,add_zero,intervalIntegral.integral_of_le hab] using heq

end
end LSV
