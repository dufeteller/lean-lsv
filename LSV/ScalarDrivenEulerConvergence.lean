import LSV.ScalarDrivenEulerEnergy
import LSV.DiscreteGronwall

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Amplification of the frozen-path consistency budget by the actual
Euler recurrence. The constant is independent of the mesh and time. -/
theorem scalarCoupledEuler_uniform_error_bound (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ t h,0<h → LipschitzWith L (d.scalarEulerVariance t h))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (n : ℕ) (r : ℝ) (hr : 0≤r)
    (hR : ∀ t,MemLp (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t) 2 (P:Measure _) ∧
      (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂(P:Measure _))≤r) :
    let C := 3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin)
    ∀ t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _) ∧
      d.scalarCoupledEulerEnergy hT.le P W n t≤(3+3*C*d.T*Real.exp (C*d.T))*r := by
  dsimp only
  let C := 3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin)
  let h := d.scalarEulerMesh n
  let E := fun k => d.scalarCoupledEulerEnergy hT.le P W n (d.scalarNormalizationGrid hT.le n k)
  have hC : 0≤C := by dsimp only [C]; exact add_nonneg (by positivity) (div_nonneg (by positivity) (mul_nonneg (by norm_num) d.amin_pos.le))
  have hh : 0≤h := (d.scalarEulerMesh_pos hT n).le
  obtain ⟨hmem,hgrid,htime⟩ := d.scalarCoupledEuler_energy_budget hT L hL P W hW n r hR
  have hg := finite_discrete_gronwall_exp E (n+1) (3*r) (C*h) (by positivity) (mul_nonneg hC hh) hgrid
  have hgridbound (k) (hk : k≤n+1) : E k≤3*r*Real.exp (C*d.T) := by
    have ht : h*(k:ℝ)≤d.T := by
      have he := d.scalarEulerMesh_covers n
      have hb := mul_le_mul_of_nonneg_left (show (k:ℝ)≤(n+1:ℕ) by exact_mod_cast hk) hh
      dsimp only [h] at hb
      nlinarith
    have hexp : Real.exp (C*h*k)≤Real.exp (C*d.T) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left ht hC])
    exact (hg k hk).trans (mul_le_mul_of_nonneg_left hexp (by positivity))
  have hsum : (∑ k∈Finset.range (n+1),E k)≤(n+1:ℕ)*(3*r*Real.exp (C*d.T)) := by
    have he := Finset.sum_le_sum (s:=Finset.range (n+1)) (fun k hk => hgridbound k (Finset.mem_range.mp hk).le)
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using he
  intro t
  refine ⟨hmem t,?_⟩
  change d.scalarCoupledEulerEnergy hT.le P W n t≤(3+3*C*d.T*Real.exp (C*d.T))*r
  calc
    _≤3*r+C*h*∑ k∈Finset.range (n+1),E k := htime t
    _≤3*r+C*h*((n+1:ℕ)*(3*r*Real.exp (C*d.T))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hh))
    _=(3+3*C*d.T*Real.exp (C*d.T))*r := by
      have he : h*(n+1:ℕ)=d.T := by simpa only [mul_comm] using d.scalarEulerMesh_covers n
      calc
        _=3*r+3*C*(h*(n+1:ℕ))*Real.exp (C*d.T)*r := by ring
        _=_ := by rw [he]; ring

/-- The true recursive Euler scheme converges to the same weak solution,
with one L2 error budget for all deterministic times. -/
theorem scalarCoupledEuler_uniform_convergence (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (L : ℝ≥0) (hL : ∀ t h,0<h → LipschitzWith L (d.scalarEulerVariance t h))
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (r : ℕ → ℝ) (hr : ∀ n,0≤r n) (hrt : Tendsto r atTop (𝓝 0))
    (hR : ∀ n t,MemLp (fun z => d.scalarFrozenEulerProcess hT.le W n t z-z t) 2 (P:Measure _) ∧
      (∫ z,(d.scalarFrozenEulerProcess hT.le W n t z-z t)^2 ∂(P:Measure _))≤r n) :
    ∃ e : ℕ → ℝ,(∀ n,0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
      ∀ n t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _) ∧
        d.scalarCoupledEulerEnergy hT.le P W n t≤e n := by
  let C := 3*d.T*(L:ℝ)^2/4+3*(L:ℝ)^2/(4*d.amin)
  let K := 3+3*C*d.T*Real.exp (C*d.T)
  have hC : 0≤C := by dsimp [C]; exact add_nonneg (by positivity) (div_nonneg (by positivity) (mul_nonneg (by norm_num) d.amin_pos.le))
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨fun n => K*r n,fun n => mul_nonneg hK (hr n),?_,?_⟩
  · simpa only [mul_zero] using hrt.const_mul K
  · intro n t
    exact d.scalarCoupledEuler_uniform_error_bound hT L hL P W hW n (r n) (hr n) (hR n) t

/-- End-to-end strong approximation from H1: no solution, stochastic
consistency bound, or recursive convergence is supplied as a hypothesis.
This does not yet assert a universal measurable strong-solution map. -/
theorem scalarEuler_exists_driven_approximation
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),
      P.map (fun z => z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      ∃ W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ,
        FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W ∧
        d.IsUniformGridItoIntegral hT.le (P:Measure _) (scalarNaturalPathFiltration d.T)
          W (d.scalarDiffusionReal hT.le) (d.scalarPathCompensated hT.le) ∧
        ∃ e : ℕ → ℝ,(∀ n,0≤e n) ∧ Tendsto e atTop (𝓝 0) ∧
          ∀ n t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _) ∧
            d.scalarCoupledEulerEnergy hT.le P W n t≤e n := by
  obtain ⟨P,h0,W,hWB,hJ,r,hr,hrt,hR⟩ :=
    d.scalarEuler_exists_consistent_weak_solution hT D DD K hK hD hDD hb hsec hc μ₀
  obtain ⟨L,hL⟩ := d.scalarEulerVariance_uniform_lipschitz D DD K hK hD hDD hb hsec hc
  exact ⟨P,h0,W,hWB,hJ,d.scalarCoupledEuler_uniform_convergence hT L hL P W hWB r hr hrt hR⟩

end OriginalLSVCoefficientValues
end
end LSV
