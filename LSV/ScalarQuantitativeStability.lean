import LSV.ScalarPerturbedCoefficientEnergy
import LSV.ScalarPerturbedMaximalEnergy
import LSV.BoundedQuantitativeGronwall

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

def scalarStabilityConstant (d : OriginalLSVCoefficientValues) : ℝ :=
  3*d.T/2+6/d.amin

theorem scalarStabilityConstant_nonneg (d : OriginalLSVCoefficientValues) (hT : 0≤d.T) :
    0≤d.scalarStabilityConstant := by
  have ha := d.amin_pos
  unfold scalarStabilityConstant
  positivity

variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T}
  {a' : ℝ × ℝ → ℝ} {ham : Measurable a'}
  {hab : ∀ t∈Icc 0 d.T,∀ x,d.amin≤a' (t,x) ∧ a' (t,x)≤d.amax}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) d.T → Ω → ℝ} {X Y : Ω → C(Icc (0:ℝ) d.T,ℝ)}

local notation "dA" => d.withScalarVariance a' ham hab

/-- The maximal error inequality with the correct constants for drift and
diffusion. The forcing is the actual coefficient error along Y. -/
theorem scalarPerturbed_maximal_gronwall
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (L : ℝ≥0)
    (hL : ∀ᵐ s ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin a' (s,x)))
    (t : Icc (0:ℝ) d.T) :
    (∫ ω,‖scalarStoppedPath t (X ω-Y ω)‖^2 ∂μ)≤
      3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
      d.scalarStabilityConstant*d.scalarVarianceMismatchEnergy hT.le a' ham hab μ Y+
      (d.scalarStabilityConstant*(L:ℝ)^2)*(∫ s in Ioc 0 t.1,d.scalarSolutionError hT.le μ X Y s) := by
  have hmax := (scalarPerturbed_maximal_energy (hT:=hT) hX hY hW hQ hW2 h0 t).2
  have hd := scalarPerturbed_diffusion_energy (hT:=hT) hX hY t
  have hv := scalarPerturbed_variance_energy (hT:=hT) hX hY hW hQ hW2 h0 L hL t
  have hB := d.scalarStabilityConstant_nonneg hT.le
  have hhalf : 3*d.T/4+12*(1/(4*d.amin))=d.scalarStabilityConstant/2 := by
    unfold scalarStabilityConstant
    field_simp
    ring
  have h1 := mul_le_mul_of_nonneg_left hv (div_nonneg hB (by norm_num : (0:ℝ)≤2))
  have h2 := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤12)
  have hcoef := congrArg (fun c => c*(∫ ω,(∫ s in Ioc 0 t.1,
    ((dA).scalarVarianceAlongPath hT.le s (X ω)-d.scalarVarianceAlongPath hT.le s (Y ω))^2) ∂μ)) hhalf
  nlinarith only [hmax,h1,h2,hcoef]

/-- Quantitative stability in the actual prefix supremum norm. The only
initial L2 premise concerns X_0-Y_0; no individual position moment is used.
The coefficient error is integrated on the entire horizon to allow direct
use of the local-in-space approximation theorem. -/
theorem scalarSDE_quantitative_stability
    (hX : (dA).IsScalarItoSolution hT.le μ ℱ W X)
    (hY : d.IsScalarItoSolution hT.le μ ℱ W Y)
    (hW : Martingale W ℱ μ) (hQ : Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ)
    (hW2 : ∀ t,MemLp (W t) 2 μ)
    (h0 : MemLp (fun ω => X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩) 2 μ)
    (L : ℝ≥0)
    (hL : ∀ᵐ s ∂volume,LipschitzWith L (fun x => extendedFactorDiffusion d.T d.amin a' (s,x)))
    (t : Icc (0:ℝ) d.T) :
    Integrable (fun ω => ‖scalarStoppedPath t (X ω-Y ω)‖^2) μ ∧
      (∫ ω,‖scalarStoppedPath t (X ω-Y ω)‖^2 ∂μ)≤
        (3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
          d.scalarStabilityConstant*d.scalarVarianceMismatchEnergy hT.le a' ham hab μ Y)*
          Real.exp ((d.scalarStabilityConstant*(L:ℝ)^2)*t.1) := by
  let E := d.scalarSolutionError hT.le μ X Y
  let A := 3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
    d.scalarStabilityConstant*d.scalarVarianceMismatchEnergy hT.le a' ham hab μ Y
  let C := d.scalarStabilityConstant*(L:ℝ)^2
  let B := 3*(∫ ω,(X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ)+
    3*(2*Real.sqrt d.amax)^2*d.T+3*(d.T*d.amax)^2
  have hBn := d.scalarStabilityConstant_nonneg hT.le
  have hA : 0≤A := by
    dsimp [A,scalarVarianceMismatchEnergy]
    exact add_nonneg (mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _)))
      (mul_nonneg hBn (integral_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))))
  have hC : 0≤C := mul_nonneg hBn (sq_nonneg _)
  have hB : 0≤B := by
    have hi : 0 ≤ ∫ ω, (X ω ⟨0,le_rfl,hT.le⟩-Y ω ⟨0,le_rfl,hT.le⟩)^2 ∂μ :=
      integral_nonneg (fun ω => sq_nonneg _)
    dsimp [B]
    positivity
  have hb (s) (_hs : s∈Icc 0 d.T) : 0≤E s ∧ E s≤B :=
    ⟨integral_nonneg (fun _ => sq_nonneg _),
      scalarPerturbed_difference_budget (hT:=hT) hX hY hW hQ hW2 h0 (scalarTimeClamp d.T hT.le s)⟩
  have he (s) (hs : s∈Icc 0 d.T) : E s≤A+C*(∫ r in Ioc 0 s,E r) := by
    let u : Icc (0:ℝ) d.T := ⟨s,hs⟩
    have hsu := scalarPerturbed_maximal_energy (hT:=hT) hX hY hW hQ hW2 h0 u
    have hp : E s≤∫ ω,‖scalarStoppedPath u (X ω-Y ω)‖^2 ∂μ := by
      change d.scalarSolutionError hT.le μ X Y u.1≤_
      rw [scalarSolutionError_at_time (hT:=hT)]
      apply integral_mono (scalarPerturbed_difference_memLp (hT:=hT) hX hY h0 u).integrable_sq hsu.1
      intro ω
      have h := pow_le_pow_left₀ (norm_nonneg _) ((scalarStoppedPath u (X ω-Y ω)).norm_coe_le_norm u) 2
      simpa only [scalarStoppedPath_apply,min_self,ContinuousMap.sub_apply,Real.norm_eq_abs,sq_abs] using h
    exact hp.trans (scalarPerturbed_maximal_gronwall (hT:=hT) hX hY hW hQ hW2 h0 L hL u)
  have hE := bounded_le_of_integral_gronwall E d.T C B A hC hB hA
    (scalarPerturbed_error_measurable (hT:=hT) hX hY) hb he
  refine ⟨(scalarPerturbed_maximal_energy (hT:=hT) hX hY hW hQ hW2 h0 t).1,?_⟩
  have hEi : IntegrableOn E (Ioc 0 t.1) :=
    (scalarPerturbed_difference_product_integrable (hT:=hT) hX hY hW hQ hW2 h0 t.1).integral_prod_left
  have hcomparison : IntegrableOn (fun s : ℝ => A*Real.exp (C*s)) (Ioc 0 t.1) :=
    (by fun_prop : Continuous (fun s : ℝ => A*Real.exp (C*s))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint := integral_mono_ae hEi hcomparison (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hE s ⟨hs.1.le,hs.2.trans t.2.2⟩)
  have hmax := scalarPerturbed_maximal_gronwall (hT:=hT) hX hY hW hQ hW2 h0 L hL t
  change (∫ ω,‖scalarStoppedPath t (X ω-Y ω)‖^2 ∂μ)≤A*Real.exp (C*t.1)
  rw [exponential_integral_equation A C t.1 t.2.1]
  exact hmax.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hint hC))

end OriginalLSVCoefficientValues
end
end LSV
