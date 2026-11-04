import LSV.ScalarVarianceReplacement
import LSV.ScalarItoMaximal
import LSV.ContinuousPathDriftEnergy

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The finite-variation bracket functional as the same continuous path. -/
def scalarBracketPath (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (z : C(Icc (0:ℝ) d.T,ℝ)) : C(Icc (0:ℝ) d.T,ℝ) :=
  ⟨fun t => d.scalarPathBracket hT t z,d.scalarPathBracket_continuous_time hT z⟩

theorem scalarBracketPath_measurable (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    Measurable (d.scalarBracketPath hT) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact d.scalarPathBracket_measurable hT t

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {a' : ℝ × ℝ → ℝ} {ham : Measurable a'}
  {hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

local notation "dA" => d.withScalarVariance a' ham hab

/-- Maximal mean-square comparison of two scalar solutions with different
local variances. Only the difference of their initial values needs an L2
moment. Both the integrability of the path supremum and its estimate are
derived from the actual completed Itô integrals. -/
theorem scalarPerturbed_maximal_energy
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t (X ω-Y ω)‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t (X ω-Y ω)‖^2 ∂μ)≤
        3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
        (3*d.T/4)*(∫ ω,(∫ s in Ioc 0 t.1,
          ((dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ)+
        12*(∫ ω,(∫ s in Ioc 0 t.1,
          ((dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω))^2) ∂μ) := by
  let I := fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩
  let JX : Ω → C(Icc (0:ℝ) d.T,ℝ) := fun ω => (dA).scalarCompensatedPath hT.le (X ω)
  let AX : Ω → C(Icc (0:ℝ) d.T,ℝ) := fun ω => (dA).scalarBracketPath hT.le (X ω)
  let J := fun ω => JX ω-d.scalarCompensatedPath hT.le (Y ω)
  let A := fun ω => AX ω-d.scalarBracketPath hT.le (Y ω)
  let V := fun s ω => (dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω)
  let S := fun s ω => (dA).scalarDiffusionReal hT.le s (X ω)-d.scalarDiffusionReal hT.le s (Y ω)
  let eV := fun ω => ∫ s in Ioc 0 t.1,(V s ω)^2
  have hIX : d.IsUniformGridItoIntegral hT.le μ ℱ W
      (fun s ω => (dA).scalarDiffusionReal hT.le s (X ω))
      (fun t ω => (dA).scalarPathCompensated hT.le t (X ω)) :=
    (d.withScalarVariance_itoIntegral_iff a' ham hab hT.le μ ℱ W _ _).mp hX.integral
  have hJM := hIX.difference_maximal_energy (hT:=hT)
    (J:=fun ω => (dA).scalarCompensatedPath hT.le (X ω))
    (K:=fun ω => d.scalarCompensatedPath hT.le (Y ω)) hY.integral
    (((dA).scalarCompensatedPath_measurable hT.le).comp hX.measurable)
    ((d.scalarCompensatedPath_measurable hT.le).comp hY.measurable)
    hX.compensated_adapted hY.compensated_adapted hW hQ hW2 t
  have hJint : Integrable (fun ω => ‖scalarStoppedPath t (J ω)‖^2) μ := hJM.1
  have hVm : Measurable (fun p : ℝ × Ω => V p.1 p.2) :=
    hX.variance_measurable.sub hY.variance_measurable
  have hVb (s ω) : |V s ω|≤2*d.amax := by
    have hh := (abs_sub _ _).trans (add_le_add ((dA).scalarVarianceAlongPath_abs_bound hT.le s (X ω))
      (d.scalarVarianceAlongPath_abs_bound hT.le s (Y ω)))
    change |V s ω|≤d.amax+d.amax at hh
    linarith
  have hVi : Integrable eV μ := bounded_time_law_square_integrable μ t.1 t.2.1 V hVm _ hVb
  have hAnorm (ω) : ‖scalarStoppedPath t (A ω)‖^2≤d.T*eV ω := by
    apply continuous_primitive_prefix_square_bound d.T hT.le (fun s => V s ω)
      (hVm.comp (measurable_id.prodMk measurable_const)) (2*d.amax) (fun s => hVb s ω) (A ω) _ t
    intro u
    change (dA).scalarPathBracket hT.le u (X ω)-d.scalarPathBracket hT.le u (Y ω)=_
    rw [(dA).scalarPathBracket_eq_integral_extended hT.le u (X ω),
      d.scalarPathBracket_eq_integral_extended hT.le u (Y ω),
      ← integral_sub ((dA).scalarVarianceAlongPath_integrable_time hT.le u.1 (X ω))
        (d.scalarVarianceAlongPath_integrable_time hT.le u.1 (Y ω))]
  have hpoint (ω) : ‖scalarStoppedPath t (X ω-Y ω)‖^2≤
      3*(I ω)^2+3*‖scalarStoppedPath t (J ω)‖^2+(3*d.T/4)*eV ω := by
    have he := continuousPath_difference_square_decomposition d.T hT.le (X ω) (Y ω) (J ω) (A ω)
      (fun u => by
        change X ω u-Y ω u=(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)+
          ((dA).scalarPathCompensated hT.le u (X ω)-d.scalarPathCompensated hT.le u (Y ω))-
          ((dA).scalarPathBracket hT.le u (X ω)-d.scalarPathBracket hT.le u (Y ω))/2
        have halg (x y x0 y0 a b : ℝ) :
            x-y=(x0-y0)+((x-x0+a/2)-(y-y0+b/2))-(a-b)/2 := by ring
        exact halg (X ω u) (Y ω u) (X ω ⟨0,le_rfl,hT.le⟩) (Y ω ⟨0,le_rfl,hT.le⟩)
          ((dA).scalarPathBracket hT.le u (X ω)) (d.scalarPathBracket hT.le u (Y ω))) t
    change ‖scalarStoppedPath t (X ω-Y ω)‖^2≤
      3*(I ω)^2+3*‖scalarStoppedPath t (J ω)‖^2+(3/4:ℝ)*‖scalarStoppedPath t (A ω)‖^2 at he
    nlinarith [hAnorm ω]
  have hboundi : Integrable (fun ω => 3*(I ω)^2+3*‖scalarStoppedPath t (J ω)‖^2+
      (3*d.T/4)*eV ω) μ :=
    ((h0.integrable_sq.const_mul 3).add (hJint.const_mul 3)).add (hVi.const_mul (3*d.T/4))
  have hsupi : Integrable (fun ω => ‖scalarStoppedPath t (X ω-Y ω)‖^2) μ := by
    apply hboundi.mono'
      ((((scalarStoppedPath_continuous t).measurable.comp (hX.measurable.sub hY.measurable)).norm.pow_const 2).aestronglyMeasurable)
    apply ae_of_all
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hpoint ω
  refine ⟨hsupi,?_⟩
  have hineq := integral_mono hsupi hboundi hpoint
  rw [integral_add (f:=fun ω => 3*(I ω)^2+3*‖scalarStoppedPath t (J ω)‖^2)
      (g:=fun ω => (3*d.T/4)*eV ω)
      ((h0.integrable_sq.const_mul 3).add (hJint.const_mul 3)) (hVi.const_mul (3*d.T/4)),
    integral_add (f:=fun ω => 3*(I ω)^2) (g:=fun ω => 3*‖scalarStoppedPath t (J ω)‖^2)
      (h0.integrable_sq.const_mul 3) (hJint.const_mul 3),
    integral_const_mul,integral_const_mul,integral_const_mul] at hineq
  have hMbound : (∫ ω,‖scalarStoppedPath t (J ω)‖^2 ∂μ)≤4*(∫ ω,(∫ s in Ioc 0 t.1,(S s ω)^2) ∂μ) := hJM.2
  dsimp only [I,eV,V,S] at hineq hMbound
  linarith

end OriginalLSVCoefficientValues
end
end LSV
