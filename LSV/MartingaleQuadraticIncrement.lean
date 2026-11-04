import LSV.ScalarEulerMartingaleLimit
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem martingale_increment_condExp_zero {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M : ι → Ω → ℝ) (hM : Martingale M ℱ μ) (s t : ι) (hst : s≤t) :
    condExp (ℱ s) μ (fun z=>M t z-M s z)=ᵐ[μ] (fun _=>0) := by
  have he := condExp_sub (hM.integrable t) (hM.integrable s) (m:=ℱ s)
  refine he.trans ?_
  filter_upwards [hM.condExp_ae_eq hst,hM.condExp_ae_eq (le_refl s)] with z ht hs
  change condExp (ℱ s) μ (M t) z-condExp (ℱ s) μ (M s) z=0
  rw [ht,hs,sub_self]

/-- If M and M²-A are martingales, their increments have exactly conditional
variance A. This includes the cross term M_s(M_t-M_s), whose integrability
is justified by L2, not by boundedness of M_s. -/
theorem martingale_quadratic_increment_condExp_zero {Ω ι : Type*}
    [MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M A : ι → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t z=>(M t z)^2-A t z) ℱ μ)
    (hM2 : ∀ t,MemLp (M t) 2 μ) (s t : ι) (hst : s≤t) :
    condExp (ℱ s) μ (fun z=>(M t z-M s z)^2-(A t z-A s z))=ᵐ[μ] (fun _=>0) := by
  let Q := fun t z=>(M t z)^2-A t z
  let R := fun z=>M t z-M s z
  have hR : MemLp R 2 μ := (hM2 t).sub (hM2 s)
  have hRi : Integrable R μ := hR.integrable (by norm_num)
  have hprod : Integrable (fun z=>M s z*R z) μ := (hM2 s).integrable_mul hR
  have hp := condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hprod hRi
  have hz := martingale_increment_condExp_zero μ ℱ M hM s t hst
  have hprod0 : condExp (ℱ s) μ (fun z=>M s z*R z)=ᵐ[μ] (fun _=>0) := by
    filter_upwards [hp,hz] with z hp hz
    change condExp (ℱ s) μ (fun z=>M s z*R z) z=M s z*condExp (ℱ s) μ R z at hp
    rw [hp,hz,mul_zero]
  have hQd : Integrable (fun z=>Q t z-Q s z) μ := (hQ.integrable t).sub (hQ.integrable s)
  have he : (fun z=>(M t z-M s z)^2-(A t z-A s z))=
      (fun z=>(Q t z-Q s z)-2*(M s z*R z)) := by funext z; dsimp [Q,R]; ring
  rw [he]
  have hsub := condExp_sub hQd (hprod.const_mul 2) (m:=ℱ s)
  have hmul := condExp_smul (m:=ℱ s) (μ:=μ) (2:ℝ) (fun z=>M s z*R z)
  have hQ0 := martingale_increment_condExp_zero μ ℱ Q hQ s t hst
  filter_upwards [hsub,hmul,hQ0,hprod0] with z hs hm hq hp
  change condExp (ℱ s) μ (fun z=>(Q t z-Q s z)-2*(M s z*R z)) z=condExp (ℱ s) μ (fun z=>Q t z-Q s z) z-
    condExp (ℱ s) μ (fun z=>2*(M s z*R z)) z at hs
  change condExp (ℱ s) μ (fun z=>2*(M s z*R z)) z=2*condExp (ℱ s) μ (fun z=>M s z*R z) z at hm
  rw [hs,hm,hq,hp]
  simp

end
end LSV
