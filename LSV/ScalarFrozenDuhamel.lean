import LSV.ScalarFrozenACTest

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Exact cancellation for the concrete three jets of the frozen test. -/
theorem scalarFrozenJet_generator_defect (a : ℝ × ℝ → ℝ) (s t x y : ℝ) :
    scalarFrozenRate a t y 0 (s,x)+a (s,x)/2*
      (scalarFrozenJet a t y 2 (s,x)-scalarFrozenJet a t y 1 (s,x))=
      scalarTerminalDefect a s t x y := by
  simp [scalarFrozenJet,scalarFrozenRate,scalarTerminalDefect]
  ring

/-- Truncated Duhamel identity for the *same* probability curve satisfying
the scalar Fokker--Planck equation. No kernel representation, density or
time continuity of a is assumed. The terminal cutoff R<t is essential here;
the terminal limit is a separate approximate-identity argument. -/
theorem scalar_curve_terminalFrozen_identity
    (q : ℝ → ProbabilityMeasure ℝ) (hq : Continuous q)
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (R t y lo hi : ℝ)
    (hR : 0≤R) (hRt : R<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,∀ x,lo≤a (s,x) ∧ a (s,x)≤hi)
    (heq : ∀ f : ℝ → ℝ,ContDiff ℝ ∞ f → HasCompactSupport f → ∀ u∈Icc 0 R,
      (∫ x,f x ∂(q u:Measure ℝ))=(∫ x,f x ∂(q 0:Measure ℝ))+
        ∫ s in 0..u,∫ x,a (s,x)/2*(deriv (deriv f) x-deriv f x) ∂(q s:Measure ℝ)) :
    (∫ x,scalarTerminalFrozenGaussian a R t x y ∂(q R:Measure ℝ))=
      (∫ x,scalarTerminalFrozenGaussian a 0 t x y ∂(q 0:Measure ℝ))+
        ∫ s in 0..R,∫ x,scalarTerminalDefect a s t x y ∂(q s:Measure ℝ) := by
  have ht : 0<t := hR.trans_lt hRt
  have hhi : 0≤hi := hlo.le.trans ((hb 0 ⟨le_rfl,ht.le⟩ 0).1.trans
    (hb 0 ⟨le_rfl,ht.le⟩ 0).2)
  let d := scalarFrozenACSpatialTest a ha R t y lo hi hR hRt hlo (fun s hs=>hb s hs y)
  have he := d.weak_equation hR q hq a ha hi hhi
    (fun s hs x=>by
      have hs' : s∈Icc 0 t := ⟨hs.1,hs.2.trans hRt.le⟩
      rw [abs_of_nonneg (hlo.le.trans (hb s hs' x).1)]
      exact (hb s hs' x).2) heq
  change (∫ x,scalarFrozenJet a t y 0 (R,x) ∂(q R:Measure ℝ))=
    (∫ x,scalarFrozenJet a t y 0 (0,x) ∂(q 0:Measure ℝ))+
      ∫ s in 0..R,∫ x,scalarFrozenRate a t y 0 (s,x)+a (s,x)/2*
        (scalarFrozenJet a t y 2 (s,x)-scalarFrozenJet a t y 1 (s,x)) ∂(q s:Measure ℝ) at he
  simp_rw [scalarFrozenJet_generator_defect] at he
  simpa [scalarFrozenJet,scalarTerminalFrozenGaussian] using he

end
end LSV
