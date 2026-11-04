import Mathlib.Topology.Instances.Real.Lemmas

open Filter
open scoped Topology
set_option autoImplicit false
namespace LSV

/-- Passage to the limit in an eventually exact scalar weak identity. -/
theorem three_pairings_limit_eq_zero
    (a b c : ℕ→ℝ) (A B C k : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hc : Tendsto c atTop (𝓝 C))
    (he : ∀ᶠ n in atTop,a n+b n+k*c n=0) : A+B+k*C=0 := by
  exact tendsto_nhds_unique ((ha.add hb).add (hc.const_mul k))
    (tendsto_const_nhds.congr' (he.mono (fun _ h=>h.symm)))

end LSV
