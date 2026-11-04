import LSV.GlobalCompactnessFromLocal
import LSV.MarginalConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Space-time strong L1 convergence preserves unit mass on almost every
time slice. The slice property is deduced from the marginal contraction,
not inferred from total space-time mass alone. -/
theorem unit_slices_of_strong_L1
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SFinite ν]
    (f : ℕ → X × Y → ℝ) (p : X × Y → ℝ)
    (hf : ∀ n, Integrable (f n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hmass : ∀ n, ∀ᵐ t ∂μ, (∫ y, f n (t,y) ∂ν)=1)
    (hstrong : Tendsto (fun n => ∫ w, |f n w-p w| ∂μ.prod ν) atTop (𝓝 0)) :
    ∀ᵐ t ∂μ, (∫ y, p (t,y) ∂ν)=1 := by
  have hM := marginal_L1_tendsto f p hf hp hstrong
  have he (n : ℕ) : (∫ t, |(∫ y,f n (t,y) ∂ν)-(∫ y,p (t,y) ∂ν)| ∂μ)=
      (∫ t,|1-(∫ y,p (t,y) ∂ν)| ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hmass n] with t ht
    rw [ht]
  simp only [he] at hM
  have hz : (∫ t,|1-(∫ y,p (t,y) ∂ν)| ∂μ)=0 :=
    tendsto_nhds_unique tendsto_const_nhds hM
  have hi : Integrable (fun t => |1-(∫ y,p (t,y) ∂ν)|) μ :=
    ((integrable_const (1:ℝ)).sub hp.integral_prod_left).abs
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun _ => abs_nonneg _)) hi).mp hz
  filter_upwards [hh] with t ht
  exact (sub_eq_zero.mp (abs_eq_zero.mp ht)).symm

/-- Construction of a single nonnegative measurable probability-density
limit from local precompactness and tight space-time tails. All subsequent
identifications can use this SAME representative and subsequence. -/
theorem global_probability_density_subsequence
    {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [SFinite ν]
    (f : ℕ → X × Y → ℝ)
    (hf : ∀ n, Integrable (f n) (μ.prod ν))
    (hpos : ∀ n, ∀ᵐ w ∂μ.prod ν,0≤f n w)
    (hmass : ∀ n, ∀ᵐ t ∂μ, (∫ y, f n (t,y) ∂ν)=1)
    (A : ι → Set (X × Y)) (hA : ∀ i, MeasurableSet (A i))
    (hlocal : ∀ i, TotallyBounded
      (range (fun n => ((hf n).restrict (s := A i)).toL1 (f n))))
    (htight : ∀ ε : ℝ, 0 < ε → ∃ i, ∀ n,
      (∫ w in (A i)ᶜ, |f n w| ∂μ.prod ν) ≤ ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ p : X × Y → ℝ,
      Measurable p ∧ (∀ w,0≤p w) ∧ Integrable p (μ.prod ν) ∧
      (∀ᵐ t ∂μ, (∫ y,p (t,y) ∂ν)=1) ∧
      Tendsto (fun n => ∫ w, |f (σ n) w-p w| ∂μ.prod ν) atTop (𝓝 0) ∧
      (∀ᵐ w ∂μ.prod ν, Tendsto (fun n => f (σ n) w) atTop (𝓝 (p w))) := by
  obtain ⟨σ,hσ,p,_,hL1⟩ :=
    global_L1_subsequence_of_local_tight (μ.prod ν) f hf A hA hlocal htight
  have hp := L1.integrable_coeFn p
  obtain ⟨k,hk,hAE⟩ := exists_subsequence_ae_of_L1
    (fun n => f (σ n)) p (fun n => hf (σ n)) hp hL1
  have hnonneg : ∀ᵐ w ∂μ.prod ν,0≤p w := by
    filter_upwards [hAE,ae_all_iff.mpr hpos] with w hw hposw
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hw
      (Eventually.of_forall (fun n => hposw (σ (k n))))
  let P : X × Y → ℝ := fun w => max (p w) 0
  have he : P =ᵐ[μ.prod ν] p := hnonneg.mono (fun w hw => max_eq_left hw)
  have hPi : Integrable P (μ.prod ν) := hp.congr he.symm
  have hPm : Measurable P := (Lp.stronglyMeasurable p).measurable.max measurable_const
  have hconv : Tendsto (fun n => ∫ w, |f ((σ ∘ k) n) w-P w| ∂μ.prod ν)
      atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫ w, |f ((σ ∘ k) n) w-P w| ∂μ.prod ν)=
        (∫ w, |f (σ (k n)) w-p w| ∂μ.prod ν) := by
      apply integral_congr_ae
      filter_upwards [he] with w hw
      simp only [Function.comp_apply,hw]
    exact (hL1.comp hk.tendsto_atTop).congr'
      (Eventually.of_forall (fun n => (heq n).symm))
  refine ⟨σ ∘ k,hσ.comp hk,P,hPm,fun _ => le_max_right _ _,hPi,?_,hconv,?_⟩
  · exact unit_slices_of_strong_L1 μ ν (fun n => f ((σ ∘ k) n)) P
      (fun n => hf ((σ ∘ k) n)) hPi (fun n => hmass ((σ ∘ k) n)) hconv
  · filter_upwards [hAE,he] with w hw hew
    simpa only [Function.comp_apply,hew] using hw

end
end LSV
