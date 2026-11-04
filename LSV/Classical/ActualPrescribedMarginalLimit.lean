import LSV.ActualPrescribedMarginalLimit
import LSV.Classical.PrescribedMarginalSampling

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The exact scalar marginals of the selected finite systems converge to
the time-windowed prescribed q, rather than to an unspecified marginal. -/
theorem sampled_marginal_L1_tendsto (S : ClassicalSelectedFiniteDensitySequence g) :
    Tendsto (fun n => ∫ tx : ℝ × ℝ, |g.sampledMarginal (n+1) tx-g.windowMarginal tx|
      ∂((volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx)))) atTop (𝓝 0) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))
  let C := ∫ tx : ℝ × ℝ, timeWindow g.T tx.1 ∂μ
  have hC : 0 ≤ C := integral_nonneg (fun tx => by
    by_cases ht : tx.1 ∈ Ioc 0 g.T <;> simp [timeWindow,ht])
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun _ => ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
  · intro b hb
    let ε := b/(2*(C+1))
    have hε : 0 < ε := div_pos hb (by linarith)
    have he : ε*(2*(C+1))=b := div_mul_cancel₀ b (by linarith)
    have hsmall : ε*C < b := by nlinarith
    obtain ⟨δ,hδ,hmod⟩ := g.sampledMarginal_error_bound ε hε
    have hmesh : ∀ᶠ n : ℕ in atTop, g.tau (n+1) ≤ δ :=
      (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g := g)).eventually (eventually_le_nhds hδ)
    filter_upwards [hmesh] with n hn
    have hi := ((g.sampledMarginal_integrable (n+1) (Nat.succ_pos n) n (diagonalPenalty n)
      (S.trajectory n)).sub g.windowMarginal_integrable).abs
    have hdom := (time_price_window_integrable g.T g.initial.Lx).const_mul ε
    have hz : ∀ᵐ tx : ℝ × ℝ ∂μ, tx.2 ∈ Icc 0 g.initial.Lx :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
    have hm := integral_mono_ae hi hdom (hz.mono (fun tx htx => hmod (n+1) (Nat.succ_pos n) hn tx htx))
    rw [integral_const_mul] at hm
    exact hm.trans_lt hsmall

/-- The marginal of the actual strong density limit equals the prescribed
scalar curve almost everywhere in (time,price), with zero temporal tails. -/
theorem actual_limit_prescribed_marginal (f : ℕ → ℕ) (hf : StrictMono f)
    (p : Lp ℝ 1 ((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly)))
    (hlim : Tendsto (S.densityL1 ∘ f) atTop (𝓝 p)) :
    (fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))) =ᵐ[
      (volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))] g.windowMarginal := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod (volume.restrict (Icc 0 g.initial.Lx))
  let M := fun tx : ℝ × ℝ => ∫ y in Icc 0 g.initial.Ly, p (tx.1,(tx.2,y))
  have hi := (measurePreserving_prodAssoc (volume : Measure ℝ) (volume.restrict (Icc 0 g.initial.Lx))
    (volume.restrict (Icc 0 g.initial.Ly))).integrable_comp_of_integrable (L1.integrable_coeFn p)
  have hMi : Integrable M μ := hi.integral_prod_left
  have hQ := g.windowMarginal_integrable
  have hP := factor_marginal_L1_tendsto volume (volume.restrict (Icc 0 g.initial.Lx))
    (volume.restrict (Icc 0 g.initial.Ly)) (fun n => S.density (f n)) p
    (fun n => S.density_integrable (f n)) (L1.integrable_coeFn p) (S.density_limit_L1_integral f p hlim)
  have hEq (n : ℕ) (tx : ℝ × ℝ) :
      (∫ y in Icc 0 g.initial.Ly, S.density (f n) (tx.1,(tx.2,y)))=g.sampledMarginal (f n+1) tx :=
    g.trajectory_factor_marginal (f n+1) (Nat.succ_pos (f n)) (f n) (diagonalPenalty (f n)) (S.trajectory (f n)) tx
  simp_rw [hEq] at hP
  have hS := S.sampled_marginal_L1_tendsto.comp hf.tendsto_atTop
  have hsum := hP.add hS
  have hb (n : ℕ) : (∫ tx, |M tx-g.windowMarginal tx| ∂μ) ≤
      (∫ tx, |g.sampledMarginal (f n+1) tx-M tx| ∂μ)+
      (∫ tx, |g.sampledMarginal (f n+1) tx-g.windowMarginal tx| ∂μ) := by
    have hSi := g.sampledMarginal_integrable (f n+1) (Nat.succ_pos (f n)) (f n)
      (diagonalPenalty (f n)) (S.trajectory (f n))
    have hAbs : Integrable (fun tx => |g.sampledMarginal (f n+1) tx-M tx|+
        |g.sampledMarginal (f n+1) tx-g.windowMarginal tx|) μ :=
      (hSi.sub hMi).abs.add (hSi.sub hQ).abs
    have hA : Integrable (fun tx => |g.sampledMarginal (f n+1) tx-M tx|) μ := (hSi.sub hMi).abs
    have hB : Integrable (fun tx => |g.sampledMarginal (f n+1) tx-g.windowMarginal tx|) μ := (hSi.sub hQ).abs
    have hh := integral_mono (hMi.sub hQ).abs hAbs (fun tx => by
      change |M tx-g.windowMarginal tx| ≤ _
      have h := abs_sub_le (M tx) (g.sampledMarginal (f n+1) tx) (g.windowMarginal tx)
      rw [abs_sub_comm (M tx) (g.sampledMarginal (f n+1) tx)] at h
      exact h)
    rwa [integral_add hA hB] at hh
  have hD : (∫ tx, |M tx-g.windowMarginal tx| ∂μ) ≤ 0 := by
    have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hsum (Filter.Eventually.of_forall hb)
    simpa only [add_zero] using hh
  have hzero : (∫ tx, |M tx-g.windowMarginal tx| ∂μ)=0 := le_antisymm hD (integral_nonneg (fun _ => abs_nonneg _))
  have hh := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _)) (hMi.sub hQ).abs).mp hzero
  exact hh.mono (fun tx htx => abs_eq_zero.mp htx |> sub_eq_zero.mp)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
