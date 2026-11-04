import LSV.WeightedProducts

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fatou with convergent upper bounds. Neither convergence of the integrals
nor uniform integrability of the nonlinear functions is assumed. -/
theorem nonnegative_fatou_moving_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) (Bn : ℕ → ℝ) (B : ℝ)
    (hfn : ∀ n, Integrable (fn n) μ) (hf : AEStronglyMeasurable f μ)
    (hn : ∀ n, ∀ᵐ x ∂μ, 0≤fn n x) (hp : ∀ᵐ x ∂μ, 0≤f x)
    (hb : ∀ n, (∫ x, fn n x ∂μ)≤Bn n)
    (hB : Tendsto Bn atTop (𝓝 B))
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => fn n x) atTop (𝓝 (f x))) :
    Integrable f μ ∧ (∫ x, f x ∂μ)≤B := by
  have hε (ε : ℝ) (hε : 0<ε) : Integrable f μ ∧ (∫ x, f x ∂μ)≤B+ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hB.eventually (gt_mem_nhds (lt_add_of_pos_right B hε)))
    apply nonnegative_fatou_bound (fun n => fn (n+N)) f (B+ε)
      (fun n => hfn _) hf (fun n => hn _) hp (fun n => (hb _).trans (hN _ (by omega)).le)
    filter_upwards [ht] with x hx
    exact hx.comp (tendsto_add_atTop_nat N)
  exact ⟨(hε 1 (by norm_num)).1,le_of_forall_pos_le_add (fun ε he => (hε ε he).2)⟩
end
end LSV
