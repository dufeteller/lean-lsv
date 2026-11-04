import LSV.ActualDensityPositiveLimit
import LSV.Classical.ActualDensityStrongCompactness

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A further common extraction gives both genuine strong L1 convergence
and almost-everywhere convergence of the ACTUAL density representatives.
Positivity and time support are preserved for that same limit. -/
theorem density_positive_strong_ae_subsequence (hg : g.SmoothFactorTimeProfile) :
    ∃ f : ℕ → ℕ, StrictMono f ∧
      ∃ p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (S.densityL1 ∘ f) atTop (𝓝 p) ∧ ‖p‖=g.T ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
        Tendsto (fun n => S.density (f n) w) atTop (𝓝 (p w))) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w) ∧
      (∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
        w.1 ∉ Ioc 0 g.T → p w=0) ∧
      (∫ w, p w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T := by
  obtain ⟨f,hf,p,hlim,hpnorm,_⟩ := S.density_strong_subsequence hg
  obtain ⟨k,hk,hAE⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  let j := f ∘ k
  have hj : StrictMono j := hf.comp hk
  have hnew : Tendsto (S.densityL1 ∘ j) atTop (𝓝 p) := hlim.comp hk.tendsto_atTop
  have hrep (n : ℕ) : S.densityL1 (j n) =ᵐ[(volume : Measure ℝ).prod
      (rectangleMeasure g.initial.Lx g.initial.Ly)] S.density (j n) := (S.density_integrable (j n)).coeFn_toL1
  have hActual : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      Tendsto (fun n => S.density (j n) w) atTop (𝓝 (p w)) := by
    filter_upwards [hAE,(ae_all_iff).mpr hrep] with w hw hr
    have he : (fun n => ((S.densityL1 ∘ f) (k n)) w)=(fun n => S.density (j n) w) := by
      funext n
      exact hr n
    rwa [he] at hw
  have hpos : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)), 0 ≤ p w := by
    filter_upwards [hActual] with w hw
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hw
      (Filter.Eventually.of_forall (fun n => S.density_nonnegative (j n) w))
  have hsupp : ∀ᵐ w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)),
      w.1 ∉ Ioc 0 g.T → p w=0 := by
    filter_upwards [hActual] with w hw
    intro ht
    have he : (fun n => S.density (j n) w)=(fun _ : ℕ => (0:ℝ)) := by
      funext n
      exact S.density_outside_time (j n) w ht
    rw [he] at hw
    exact tendsto_nhds_unique hw tendsto_const_nhds
  have hmass : (∫ w, p w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=g.T := by
    have he : (∫ w, p w ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))=‖p‖ := by
      rw [L1.norm_eq_integral_norm]
      apply integral_congr_ae
      filter_upwards [hpos] with w hw
      simp only [Real.norm_eq_abs,abs_of_nonneg hw]
    exact he.trans hpnorm
  exact ⟨j,hj,p,hnew,hpnorm,hActual,hpos,hsupp,hmass⟩
end ClassicalSelectedFiniteDensitySequence
end
end LSV
