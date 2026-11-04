import LSV.FiniteHorizonBrownian
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem martingale_of_increment_condExp_zero {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (M : ι → Ω → ℝ)
    (ha : StronglyAdapted ℱ M) (hi : ∀ t,Integrable (M t) μ)
    (hz : ∀ s t,s≤t → condExp (ℱ s) μ (fun ω => M t ω-M s ω)=ᵐ[μ](fun _ => 0)) :
    Martingale M ℱ μ := by
  refine ⟨ha,fun s t hst => ?_⟩
  have he := condExp_sub (hi t) (hi s) (m:=ℱ s)
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (ha s) (hi s)] at he
  filter_upwards [he,hz s t hst] with ω he hz
  change condExp (ℱ s) μ (fun ω => M t ω-M s ω) ω=condExp (ℱ s) μ (M t) ω-M s ω at he
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} {hT : 0≤T}
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {W : Icc (0:ℝ) T → Ω → ℝ}

theorem FiniteHorizonBrownian.memLp_two (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (t : Icc (0:ℝ) T) : MemLp (W t) 2 μ :=
  (hW.hasLaw t).memLp (memLp_id_gaussianReal' 2 (by norm_num))

/-- Conditional moments follow from independence of the entire past,
using the Gaussian increment law of the same Brownian motion. -/
theorem FiniteHorizonBrownian.increment_condExp
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (s t : Icc (0:ℝ) T) (hst : s≤t) (f : ℝ → ℝ) (hf : Measurable f) :
    condExp (ℱ s) μ (fun ω => f (W t ω-W s ω))=ᵐ[μ]
      (fun _ => ∫ x,f x ∂gaussianReal 0 ⟨t.1-s.1,sub_nonneg.mpr hst⟩) := by
  have hm : Measurable (fun ω => W t ω-W s ω) :=
    ((hW.stronglyAdapted t).mono (ℱ.le t)).measurable.sub
      ((hW.stronglyAdapted s).mono (ℱ.le s)).measurable
  have hs : StronglyMeasurable[MeasurableSpace.comap (fun ω => W t ω-W s ω)
      (inferInstance : MeasurableSpace ℝ)] (fun ω => f (W t ω-W s ω)) :=
    (hf.comp (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have he := condExp_indep_eq hm.comap_le (ℱ.le s) hs (hW.increment_indep s t hst).symm
  have hi := (hW.increment_law s t hst).integral_comp hf.aestronglyMeasurable
  simp only [Function.comp_def] at hi
  simpa only [hi] using he

theorem FiniteHorizonBrownian.increment_condExp_zero
    (hW : FiniteHorizonBrownian T hT μ ℱ W) (s t : Icc (0:ℝ) T) (hst : s≤t) :
    condExp (ℱ s) μ (fun ω => W t ω-W s ω)=ᵐ[μ](fun _ => 0) := by
  exact (hW.increment_condExp s t hst id measurable_id).trans
    (ae_of_all _ (fun _ => integral_id_gaussianReal))

theorem FiniteHorizonBrownian.martingale
    (hW : FiniteHorizonBrownian T hT μ ℱ W) : Martingale W ℱ μ :=
  martingale_of_increment_condExp_zero μ ℱ W hW.stronglyAdapted
    (fun t => (hW.memLp_two t).integrable (by norm_num)) hW.increment_condExp_zero

theorem FiniteHorizonBrownian.increment_square_condExp
    (hW : FiniteHorizonBrownian T hT μ ℱ W) (s t : Icc (0:ℝ) T) (hst : s≤t) :
    condExp (ℱ s) μ (fun ω => (W t ω-W s ω)^2)=ᵐ[μ](fun _ => t.1-s.1) := by
  let v : ℝ≥0 := ⟨t.1-s.1,sub_nonneg.mpr hst⟩
  have he := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at he
  simp only [integral_id_gaussianReal,sub_zero] at he
  change (∫ x,x^2 ∂gaussianReal 0 v)=t.1-s.1 at he
  exact (hW.increment_condExp s t hst (fun x => x^2) (measurable_id.pow_const 2)).trans
    (ae_of_all _ (fun _ => he))

/-- W²-t is derived to be a martingale. It is not an extra assumption
attached to a generic Brownian motion or to pathwise uniqueness. -/
theorem FiniteHorizonBrownian.square_martingale
    (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    Martingale (fun t ω => (W t ω)^2-t.1) ℱ μ := by
  apply martingale_of_increment_condExp_zero μ ℱ _
    (fun t => ((hW.stronglyAdapted t).pow 2).sub stronglyMeasurable_const)
    (fun t => (hW.memLp_two t).integrable_sq.sub (integrable_const t.1))
  intro s t hst
  let R := fun ω => W t ω-W s ω
  have hR : MemLp R 2 μ := (hW.memLp_two t).sub (hW.memLp_two s)
  have hRi := hR.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have hprod : Integrable (fun ω => W s ω*R ω) μ := (hW.memLp_two s).integrable_mul hR
  have hp := condExp_mul_of_stronglyMeasurable_left (hW.stronglyAdapted s) hprod hRi
  have hz := hW.increment_condExp_zero s t hst
  have hp0 : condExp (ℱ s) μ (fun ω => W s ω*R ω)=ᵐ[μ](fun _ => 0) := by
    filter_upwards [hp,hz] with ω hp hz
    change condExp (ℱ s) μ (fun ω => W s ω*R ω) ω=W s ω*condExp (ℱ s) μ R ω at hp
    rw [hp,hz,mul_zero]
  have hs := condExp_sub hR.integrable_sq (integrable_const (t.1-s.1)) (m:=ℱ s)
  rw [condExp_const (ℱ.le s)] at hs
  have hs0 : condExp (ℱ s) μ (fun ω => (R ω)^2-(t.1-s.1))=ᵐ[μ](fun _ => 0) := by
    filter_upwards [hs,hW.increment_square_condExp s t hst] with ω hs hsq
    change condExp (ℱ s) μ (fun ω => (R ω)^2-(t.1-s.1)) ω=
      condExp (ℱ s) μ (fun ω => (R ω)^2) ω-(t.1-s.1) at hs
    rw [hs,hsq,sub_self]
  have he : (fun ω => ((W t ω)^2-t.1)-((W s ω)^2-s.1))=
      (fun ω => ((R ω)^2-(t.1-s.1))+2*(W s ω*R ω)) := by funext ω; dsimp [R]; ring
  change condExp (ℱ s) μ (fun ω => ((W t ω)^2-t.1)-((W s ω)^2-s.1))=ᵐ[μ](fun _ => 0)
  rw [he]
  have hsum := condExp_add (hR.integrable_sq.sub (integrable_const (t.1-s.1)))
    (hprod.const_mul 2) (m:=ℱ s)
  have hmul := condExp_smul (m:=ℱ s) (μ:=μ) (2:ℝ) (fun ω => W s ω*R ω)
  filter_upwards [hsum,hmul,hs0,hp0] with ω hsum hmul hs0 hp0
  change condExp (ℱ s) μ (fun ω => ((R ω)^2-(t.1-s.1))+2*(W s ω*R ω)) ω=
    condExp (ℱ s) μ (fun ω => (R ω)^2-(t.1-s.1)) ω+
      condExp (ℱ s) μ (fun ω => 2*(W s ω*R ω)) ω at hsum
  change condExp (ℱ s) μ (fun ω => 2*(W s ω*R ω)) ω=
    2*condExp (ℱ s) μ (fun ω => W s ω*R ω) ω at hmul
  rw [hsum,hmul,hs0,hp0]
  ring

end
end LSV
