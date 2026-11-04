import LSV.ContinuousCoefficientSampling
import LSV.Classical.ActualDensityPositiveLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

/-- Continuity on the actual compact cylinder supplies a common sampling
modulus before the grid or finite trajectory is chosen. -/
theorem continuous_coefficient_cell_modulus (g : ClassicalPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N (hN : 0 < N), g.tau N ≤ δ →
      ∀ i : Fin N, ∀ t ∈ gridTimeCell (g.tau N) i,
      ∀ z ∈ Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly,
        |F (((i.val:ℝ)+1)*g.tau N,z)-F (t,z)| ≤ ε := by
  let K := Icc 0 g.T ×ˢ (Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hK.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨δ,hδ,?_⟩
  intro N hN hτ i t ht z hz
  have hτ0 := (g.tau_positive N hN).le
  have he : ((i.val:ℝ)+1)*g.tau N=g.time N i.succ := by
    simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
  have htime : t ∈ Icc 0 g.T := by
    have hh := gridTimeCell_subset (g.tau N) hτ0 i ht
    rw [g.total_grid_time N hN] at hh
    exact ⟨hh.1.le,hh.2⟩
  have hEnd : (((i.val:ℝ)+1)*g.tau N,z) ∈ K := ⟨by rw [he]; exact g.time_mem N hN i.succ,hz⟩
  have hHere : (t,z) ∈ K := ⟨htime,hz⟩
  have hdist : dist (((i.val:ℝ)+1)*g.tau N,z) (t,z) < δ := by
    rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2),max_eq_left]
    · have hh : ((i.val:ℝ)+1)*g.tau N-t < g.tau N := by
        have hl := ht.1
        linarith
      exact hh.trans_le hτ
    · exact sub_nonneg.mpr ht.2
  exact (hmod _ hEnd _ hHere hdist).le

end ClassicalPeriodicScalarCurve
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Sampling error for the actual common density sequence tends to zero
in strong space-time L1. This uses only continuity of the coefficient. -/
theorem coefficient_sampling_error_tendsto (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    Tendsto (fun n => ∫ w : ℝ × (ℝ × ℝ),
      |(S.trajectory n).gridSampledProduct F w.1 w.2-F w*S.density n w|
      ∂((volume : Measure ℝ).prod (rectangleMeasure g.initial.Lx g.initial.Ly))) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
  · intro b hb
    let ε := b/(2*(g.T+1))
    have hε : 0 < ε := div_pos hb (by linarith [g.positive_T])
    have hsmall : ε*g.T < b := by
      have he : ε*(2*(g.T+1))=b := div_mul_cancel₀ b (by linarith [g.positive_T])
      nlinarith [g.positive_T]
    obtain ⟨δ,hδ,hmod⟩ := g.continuous_coefficient_cell_modulus F hF ε hε
    have hmesh : ∀ᶠ n : ℕ in atTop, g.tau (n+1) ≤ δ :=
      (ClassicalSelectedFiniteDensitySequence.time_mesh_tendsto (g := g)).eventually (eventually_le_nhds hδ)
    filter_upwards [hmesh] with n hn
    have hh := (S.trajectory n).gridSampledProduct_error F hF ε hε.le
      (hmod (n+1) (Nat.succ_pos n) hn)
    have htime : ((n+1:ℕ):ℝ)*(g.toScalarGrid (n+1) (Nat.succ_pos n)).tau=g.T :=
      g.total_grid_time (n+1) (Nat.succ_pos n)
    rw [htime] at hh
    exact hh.2.trans_lt hsmall
end ClassicalSelectedFiniteDensitySequence
end
end LSV
