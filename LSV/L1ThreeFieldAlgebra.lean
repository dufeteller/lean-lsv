import LSV.BoundedMomentL1Algebra
open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem strong_L1_add_sub (an bn cn : ℕ → Ω → ℝ) (a b c : Ω → ℝ)
    (ha : ∀ n, Integrable (an n) μ) (hb : ∀ n, Integrable (bn n) μ) (hc : ∀ n, Integrable (cn n) μ)
    (hai : Integrable a μ) (hbi : Integrable b μ) (hci : Integrable c μ)
    (hat : Tendsto (fun n => ∫ w, |an n w-a w| ∂μ) atTop (𝓝 0))
    (hbt : Tendsto (fun n => ∫ w, |bn n w-b w| ∂μ) atTop (𝓝 0))
    (hct : Tendsto (fun n => ∫ w, |cn n w-c w| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, |(an n w+bn n w-cn n w)-(a w+b w-c w)| ∂μ) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => abs_nonneg _)) _
    (by simpa only [zero_add] using (hat.add hbt).add hct)
  intro n
  have hi1 : Integrable (fun w => |an n w-a w|) μ := ((ha n).sub hai).abs
  have hi2 : Integrable (fun w => |bn n w-b w|) μ := ((hb n).sub hbi).abs
  have hi3 : Integrable (fun w => |cn n w-c w|) μ := ((hc n).sub hci).abs
  have his : Integrable (fun w => |(an n w+bn n w-cn n w)-(a w+b w-c w)|) μ :=
    ((((ha n).add (hb n)).sub (hc n)).sub ((hai.add hbi).sub hci)).abs
  have hi12 : Integrable (fun w => |an n w-a w|+|bn n w-b w|) μ := hi1.add hi2
  rw [← integral_add hi1 hi2,← integral_add hi12 hi3]
  apply integral_mono his (hi12.add hi3)
  intro w
  change |(an n w+bn n w-cn n w)-(a w+b w-c w)|≤(|an n w-a w|+|bn n w-b w|)+|cn n w-c w|
  calc
    _ = |((an n w-a w)+(bn n w-b w))-(cn n w-c w)| := by congr 1 <;> ring
    _ ≤ _ := (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
end
end LSV
