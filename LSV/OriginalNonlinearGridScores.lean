import LSV.OriginalNonlinearScalarGrid
import LSV.OriginalConstructedScalarScores

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The score used by the nonlinear entropy is the derivative of its
actual marginal, hence the score of the constructed scalar density. -/
theorem TorusLSVData.score_eq_classical {d : SmoothPeriodicScalarInput}
    (g : ClassicalPeriodicScalarDensity d) (e : TorusLSVData) (t : ℝ)
    (hq : e.q=(fun x => g.jet 0 (t,x))) (x : ℝ) :
    e.S x=g.score (t,x) := by
  have hd : deriv e.q=(fun x => g.jet 1 (t,x)) := by
    rw [hq]
    exact funext (fun x => (g.spatial 0 t x).deriv)
  dsimp [TorusLSVData.S,ClassicalPeriodicScalarDensity.score]
  rw [hd,hq]

namespace OriginalLSVCoefficientValues

/-- A uniform score constant for the actual nonlinear states, rather than
for an unrelated scalar curve. It is chosen before the expanding-torus
index, the initial law, the time grid, the Fourier cutoff and the penalty.
Only the original weak spatial derivatives of a are assumed. -/
theorem original_finite_grid_with_uniform_scores (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (K p : ℝ) (hK : 0≤K) (hp : 0<p)
    (Da DDa : ℝ × ℝ → ℝ) (hDm : Measurable Da) (hDDm : Measurable DDa)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T}, |Da z|+|DDa z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => Da (t,x)) ∧
      HasWeakScalarDerivative (fun x => Da (t,x)) (fun x => DDa (t,x))) :
    ∃ C : ℝ, 0<C ∧ ∀ n lam (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ × ℝ)),
      ∀ N (hN : 0<N) m κ, 0<κ →
      let g := d.classicalScalarCurve hT n lam hlam μ₀
      ∃ D : Fin (N+1) → TorusLSVData,
        D 0=d.initialData n lam hlam μ₀ ∧
        (∀ k, (D k).Lx=2*driftTorusRadius n ∧ (D k).Ly=2*driftTorusRadius n ∧
          (D k).q=(fun x => g.density.jet 0 (g.time N k,x))) ∧
        (∀ k, rectIntegral (2*driftTorusRadius n) (2*driftTorusRadius n)
          (fun x y => (D k).p (x,y))=1) ∧
        (∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ)) ∧
        ∀ i : Fin N,
          (∫ x in Icc 0 (2*driftTorusRadius n), (D i.succ).q x*|(D i.succ).S x|^p)≤
            C*(1+(1/(g.time N i.succ))^(p/2)) := by
  obtain ⟨C,hC,hscore⟩ := d.scalarClassicalDensity_uniform_scores hT K p hK hp
    Da DDa hDm hDDm hb hsec
  refine ⟨C,hC,?_⟩
  intro n lam hlam μ₀ N hN m κ hκ
  let g := d.classicalScalarCurve hT n lam hlam μ₀
  obtain ⟨D,hinit,hprofile,hmass,hstep⟩ := d.original_finite_fourier_grid_exists
    hT n lam hlam μ₀ N hN m κ hκ
  refine ⟨D,hinit,hprofile,hmass,hstep,?_⟩
  intro i
  have ht : g.time N i.succ∈Ioc 0 d.T := by
    refine ⟨?_,(g.time_mem N hN i.succ).2⟩
    change 0<(i.succ.val:ℝ)*g.tau N
    exact mul_pos (Nat.cast_pos.mpr (Nat.succ_pos i.val)) (g.tau_positive N hN)
  have hs := hscore n lam hlam μ₀ (g.time N i.succ) ht
  have hq := (hprofile i.succ).2.2
  have he (x : ℝ) := (D i.succ).score_eq_classical g.density (g.time N i.succ) hq x
  simp_rw [hq,he]
  exact hs

end OriginalLSVCoefficientValues
end
end LSV
