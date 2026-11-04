import LSV.ScalarSDECoefficientEnergy
import LSV.BoundedIntegralGronwall

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

/-- The actual Gronwall inequality for two solutions with a common initial
value. The drift's factor 1/2 and the square-root ellipticity factor are
kept separate. -/
theorem IsScalarItoSolution.difference_gronwall
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (L : ℝ≥0) (hL : ∀ᵐ s ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (s,x)))
    (t : Icc (0:ℝ) d.T) :
    d.scalarSolutionError hT.le μ X Y t.1≤
      (d.T*(L:ℝ)^2/2+2*((L:ℝ)^2/(4*d.amin)))*
        ∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s := by
  let A := fun ω => d.scalarPathBracket hT.le t (X ω)-d.scalarPathBracket hT.le t (Y ω)
  let M := fun ω => d.scalarPathCompensated hT.le t (X ω)-d.scalarPathCompensated hT.le t (Y ω)
  let V := fun s ω => d.scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω)
  have hA : Integrable (fun ω => (A ω)^2) μ :=
    ((hX.bracket_memLp t).sub (hY.bracket_memLp t)).integrable_sq
  have hM : Integrable (fun ω => (M ω)^2) μ :=
    ((hX.integral.integral_memLp t).sub (hY.integral.integral_memLp t)).integrable_sq
  have hVm : Measurable (fun p : ℝ × Ω => V p.1 p.2) := hX.variance_measurable.sub hY.variance_measurable
  have hVb (s ω) : |V s ω|≤2*d.amax := by
    have he := (abs_sub _ _).trans (add_le_add (d.scalarVarianceAlongPath_abs_bound hT.le s (X ω))
      (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
    change |d.scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω)|≤_
    linarith
  have hVi := bounded_time_law_square_integrable μ t.1 t.2.1 V hVm _ hVb
  have hAb : (∫ ω,(A ω)^2 ∂μ)≤d.T*(∫ ω,(∫ s in Ioc 0 t.1,(V s ω)^2) ∂μ) := by
    have he := integral_mono hA (hVi.const_mul t.1)
      (fun ω => d.scalarPathBracket_difference_square_bound hT.le t (X ω) (Y ω))
    rw [integral_const_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right t.2.2
      (integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))))
  have he := integral_mono_ae (hX.difference_memLp (hT:=hT) hY h0 t).integrable_sq
    ((hM.const_mul 2).add (hA.const_mul (1/2:ℝ))) (by
      filter_upwards [scalarSolution_difference_identity (hT:=hT) h0 t] with ω hω
      change (X ω t-Y ω t)^2≤2*(M ω)^2+(1/2:ℝ)*(A ω)^2
      change X ω t-Y ω t=M ω-A ω/2 at hω
      rw [hω]
      nlinarith [sq_nonneg (M ω+A ω/2)])
  simp only [Pi.add_apply] at he
  rw [integral_add (hM.const_mul 2) (hA.const_mul (1/2:ℝ)),integral_const_mul,integral_const_mul] at he
  have hMb : (∫ ω,(M ω)^2 ∂μ)≤((L:ℝ)^2/(4*d.amin))*
      ∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s := by
    rw [show (∫ ω,(M ω)^2 ∂μ)=_ from
      hX.integral.difference_isometry (hT:=hT) hY.integral hW hQ hW2 t]
    exact hX.diffusion_energy_le_error (hT:=hT) hY hW hQ hW2 h0 L hL t
  have hV := hX.variance_energy_le_error (hT:=hT) hY hW hQ hW2 h0 L hL t
  have hAb' := hAb.trans (mul_le_mul_of_nonneg_left hV hT.le)
  rw [scalarSolutionError_at_time (hT:=hT)]
  nlinarith only [he,hMb,hAb']

/-- Pathwise uniqueness for the actual completed stochastic integral.
The conclusion is equality outside one null set simultaneously at all
times, not merely equality in law or separately almost surely. -/
theorem IsScalarItoSolution.pathwise_unique_of_lipschitz
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩)
    (L : ℝ≥0) (hL : ∀ᵐ s ∂volume,
      LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin d.a (s,x))) : X=ᵐ[μ]Y := by
  let B := 2*(2*Real.sqrt d.amax)^2*d.T+2*(d.T*d.amax)^2
  let C := d.T*(L:ℝ)^2/2+2*((L:ℝ)^2/(4*d.amin))
  have hmin := d.amin_pos
  have hC : 0≤C := by dsimp [C]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hb (s : ℝ) (_hs : s∈Icc 0 d.T) :
      0≤d.scalarSolutionError hT.le μ X Y s ∧ d.scalarSolutionError hT.le μ X Y s≤B :=
    ⟨integral_nonneg (fun _ => sq_nonneg _),
      hX.difference_budget (hT:=hT) hY hW hQ hW2 h0 (scalarTimeClamp d.T hT.le s)⟩
  have he (s : ℝ) (hs : s∈Icc 0 d.T) :
      d.scalarSolutionError hT.le μ X Y s≤C*∫ r in Ioc 0 s,d.scalarSolutionError hT.le μ X Y r :=
    hX.difference_gronwall (hT:=hT) hY hW hQ hW2 h0 L hL ⟨s,hs⟩
  have hz := bounded_zero_of_integral_gronwall (d.scalarSolutionError hT.le μ X Y)
    d.T C B hC hB (scalarSolutionError_measurable (hT:=hT) hX hY) hb he
  have ht (t : Icc (0:ℝ) d.T) : ∀ᵐ ω ∂μ,X ω t=Y ω t := by
    have he := hz t.1 t.2
    rw [scalarSolutionError_at_time (hT:=hT)] at he
    have hh := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (X ω t-Y ω t))
      (hX.difference_memLp (hT:=hT) hY h0 t).integrable_sq).mp he
    filter_upwards [hh] with ω hω
    change (X ω t-Y ω t)^2=0 at hω
    nlinarith [sq_nonneg (X ω t-Y ω t)]
  obtain ⟨S,hSc,hSd⟩ := TopologicalSpace.exists_countable_dense (Icc (0:ℝ) d.T)
  letI : Countable S := hSc.to_subtype
  have hh : ∀ᵐ ω ∂μ,∀ t:S,X ω t.val=Y ω t.val := ae_all_iff.mpr (fun t:S => ht t.val)
  filter_upwards [hh] with ω hω
  apply ContinuousMap.ext
  intro t
  have he : EqOn (X ω) (Y ω) S := fun r hr => hω ⟨r,hr⟩
  exact he.closure (X ω).continuous (Y ω).continuous (hSd t)

/-- Original H1 supplies the spatial Lipschitz estimate. There is no
additional regularity or initial-moment hypothesis in this wrapper. -/
theorem scalarSDE_pathwise_unique
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x => d.a (t,x)) (fun x => D (t,x)) ∧
      HasWeakScalarDerivative (fun x => D (t,x)) (fun x => DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x => d.a (t,x)))
    (hX : d.IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : ∀ᵐ ω ∂μ,X ω ⟨0,⟨le_rfl,hT.le⟩⟩=Y ω ⟨0,⟨le_rfl,hT.le⟩⟩) : X=ᵐ[μ]Y := by
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  exact hX.pathwise_unique_of_lipschitz (hT:=hT) hY hW hQ hW2 h0 L hL

end OriginalLSVCoefficientValues
end
end LSV
