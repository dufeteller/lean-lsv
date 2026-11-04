import LSV.ScalarEulerIncrementMGF
import LSV.ScalarEulerPriceMartingale
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The centered innovation of the actual time-averaged Gaussian kernel. -/
def scalarEulerInnovation (d : OriginalLSVCoefficientValues) (h : ℝ)
    (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  z (n+1)-z n+h*d.scalarEulerVariance ((n:ℝ)*h) h (z n)/2

def scalarEulerCompensated (d : OriginalLSVCoefficientValues) (h : ℝ)
    (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k∈Finset.range n,d.scalarEulerInnovation h k z

/-- Discrete predictable variance, using the original coefficient integrated
over each time cell. -/
def scalarEulerBracket (d : OriginalLSVCoefficientValues) (h : ℝ)
    (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k∈Finset.range n,h*d.scalarEulerVariance ((k:ℝ)*h) h (z k)

theorem scalarEulerInnovation_measurable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) : Measurable (d.scalarEulerInnovation h n) := by
  have hv := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
  unfold scalarEulerInnovation
  fun_prop

theorem scalarEulerCompensated_measurable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) : Measurable (d.scalarEulerCompensated h n) := by
  unfold scalarEulerCompensated
  exact Finset.measurable_sum _ (fun k _=>d.scalarEulerInnovation_measurable h k)

theorem scalarEulerBracket_measurable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) : Measurable (d.scalarEulerBracket h n) := by
  unfold scalarEulerBracket
  apply Finset.measurable_sum
  intro k hk
  have hv := d.scalarEulerVariance_measurable ((k:ℝ)*h) h
  fun_prop

theorem scalarEulerCompensated_eq (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    d.scalarEulerCompensated h n z=z n-z 0+d.scalarEulerBracket h n z/2 := by
  simp only [scalarEulerCompensated,scalarEulerInnovation,scalarEulerBracket,
    Finset.sum_add_distrib,← Finset.sum_div,Finset.sum_range_sub]

theorem scalarEulerCompensated_past (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    d.scalarEulerCompensated h n (scalarPastExtension n (frestrictLe n z))=
      d.scalarEulerCompensated h n z := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [scalarEulerInnovation,scalarPastExtension,show k≤n by omega,
    show k+1≤n by omega,frestrictLe_apply]

theorem scalarEulerBracket_past (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) (z : ℕ → ℝ) :
    d.scalarEulerBracket h n (scalarPastExtension n (frestrictLe n z))=
      d.scalarEulerBracket h n z := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [scalarPastExtension,show k≤n by omega,frestrictLe_apply]

theorem scalarEulerBracket_bounds (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (n : ℕ) (z : ℕ → ℝ) :
    0≤d.scalarEulerBracket h n z ∧ d.scalarEulerBracket h n z≤(n:ℝ)*h*d.amax := by
  have hv := fun (k : ℕ)=>d.scalarEulerVariance_bounds ((k:ℝ)*h) h hh (z k)
  constructor
  · exact Finset.sum_nonneg (fun k _=>mul_nonneg hh.le (d.amin_pos.le.trans (hv k).1))
  · calc d.scalarEulerBracket h n z
        ≤∑ _k∈Finset.range n,h*d.amax :=
          Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hv k).2 hh.le)
      _ = _ := by simp [mul_assoc]

theorem scalarEulerKernel_innovation_memLp (d : OriginalLSVCoefficientValues)
    (t h x : ℝ) :
    MemLp (fun y=>y-x+h*d.scalarEulerVariance t h x/2) 2 (d.scalarEulerKernel t h x) := by
  rw [d.scalarEulerKernel_apply]
  exact ((memLp_id_gaussianReal 2).sub (memLp_const x)).add (memLp_const _)

theorem scalarEulerKernel_innovation_mean (d : OriginalLSVCoefficientValues)
    (t h x : ℝ) :
    (∫ y,y-x+h*d.scalarEulerVariance t h x/2 ∂d.scalarEulerKernel t h x)=0 := by
  have hi : Integrable (fun y=>y-x) (d.scalarEulerKernel t h x) := by
    rw [d.scalarEulerKernel_apply]
    exact ((memLp_id_gaussianReal 1).integrable (by norm_num)).sub (integrable_const _)
  rw [integral_add hi (integrable_const _),d.scalarEulerKernel_mean_increment]
  simp only [integral_const,probReal_univ,one_smul]
  ring

theorem scalarEulerKernel_innovation_second (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    (∫ y,(y-x+h*d.scalarEulerVariance t h x/2)^2 ∂d.scalarEulerKernel t h x)=
      h*d.scalarEulerVariance t h x := by
  convert d.scalarEulerKernel_centered_second_moment t h hh x using 1 <;> congr 1
  funext y
  ring

/-- L2 integrability of innovations is proved without integrability of Z_0. -/
theorem scalarEulerInnovation_memLp (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    MemLp (d.scalarEulerInnovation h n) 2 (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  let F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ≥0∞ := fun zy=>
    ENNReal.ofReal ((zy.2-zy.1 ⟨n,by simp⟩+
      h*d.scalarEulerVariance ((n:ℝ)*h) h (zy.1 ⟨n,by simp⟩)/2)^2)
  have hF : Measurable F := by
    have hv := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
    dsimp [F]
    fun_prop
  have he (z : ℕ → ℝ) : ENNReal.ofReal ((d.scalarEulerInnovation h n z)^2)=
      F (frestrictLe n z,z (n+1)) := rfl
  have hbound : (∫⁻ z,ENNReal.ofReal ((d.scalarEulerInnovation h n z)^2)
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤ENNReal.ofReal (h*d.amax) := by
    simp_rw [he]
    rw [d.scalarEuler_lintegral_next h μ₀ n F hF]
    apply (lintegral_mono (g:=fun _=>ENNReal.ofReal (h*d.amax)) (fun z=>?_)).trans_eq (by simp)
    dsimp [F]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (d.scalarEulerKernel_innovation_memLp ((n:ℝ)*h) h (z n)).integrable_sq
      (ae_of_all _ (fun y=>sq_nonneg _)),d.scalarEulerKernel_innovation_second _ h hh]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (d.scalarEulerVariance_bounds _ h hh (z n)).2 hh.le)
  apply (memLp_two_iff_integrable_sq (d.scalarEulerInnovation_measurable h n).aestronglyMeasurable).mpr
  refine ⟨(d.scalarEulerInnovation_measurable h n).pow_const 2 |>.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs,abs_pow, sq_abs]
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

theorem scalarEulerCompensated_memLp (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    MemLp (d.scalarEulerCompensated h n) 2 (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  exact memLp_finsetSum _ (fun k _=>d.scalarEulerInnovation_memLp h hh μ₀ k)

theorem scalarEulerBracket_integrable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (d.scalarEulerBracket h n) (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  apply Integrable.mono' (integrable_const ((n:ℝ)*h*d.amax))
    (d.scalarEulerBracket_measurable h n).aestronglyMeasurable
  exact ae_of_all _ (fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (d.scalarEulerBracket_bounds h hh n z).1]
    exact (d.scalarEulerBracket_bounds h hh n z).2)

/-- Conditional integration of a prefix and the next state, under the
concrete Ionescu--Tulcea law. -/
theorem scalarEuler_condExp_next (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ)
    (F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ) (hF : Measurable F)
    (hi : Integrable (fun z : ℕ → ℝ=>F (frestrictLe n z,z (n+1)))
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ) n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
      (fun z=>F (frestrictLe n z,z (n+1))) =ᵐ[(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))]
      (fun z=>∫ y,F (frestrictLe n z,y) ∂d.scalarEulerKernel ((n:ℝ)*h) h (z n)) := by
  rw [piLE_eq_comap_frestrictLe]
  have he := condExp_prod_ae_eq_integral_condDistrib (measurable_frestrictLe n)
    (Y:=fun z : ℕ → ℝ=>z (n+1)) (measurable_pi_apply (n+1)).aemeasurable
    hF.stronglyMeasurable hi
  have hk := ae_of_ae_map (measurable_frestrictLe n).aemeasurable
    (d.scalarEulerTrajectoryLaw_condDistrib h μ₀ n)
  filter_upwards [he,hk] with z hz hzk
  rw [hz,hzk]
  rfl

end OriginalLSVCoefficientValues

theorem scalar_prefix_stronglyMeasurable (n : ℕ) (f : (ℕ → ℝ) → ℝ)
    (hf : Measurable f)
    (hp : ∀ z,f (scalarPastExtension n (frestrictLe n z))=f z) :
    StronglyMeasurable[piLE (X:=fun _ : ℕ=>ℝ) n] f := by
  rw [piLE_eq_comap_frestrictLe]
  have hm := (hf.comp (scalarPastExtension_measurable n)).comp
    (comap_measurable (frestrictLe (π:=fun _ : ℕ=>ℝ) n))
  have he : (f ∘ scalarPastExtension n) ∘ frestrictLe n=f := funext hp
  rw [he] at hm
  exact hm.stronglyMeasurable

namespace OriginalLSVCoefficientValues

theorem scalarEulerCompensated_adapted (d : OriginalLSVCoefficientValues) (h : ℝ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ)) (d.scalarEulerCompensated h) := by
  intro n
  exact scalar_prefix_stronglyMeasurable n _ (d.scalarEulerCompensated_measurable h n)
    (d.scalarEulerCompensated_past h n)

theorem scalarEulerBracket_adapted (d : OriginalLSVCoefficientValues) (h : ℝ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ)) (d.scalarEulerBracket h) := by
  intro n
  exact scalar_prefix_stronglyMeasurable n _ (d.scalarEulerBracket_measurable h n)
    (d.scalarEulerBracket_past h n)

theorem scalarEulerCompensated_condExp (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ) n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) (d.scalarEulerCompensated h (n+1))
      =ᵐ[(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))] d.scalarEulerCompensated h n := by
  let F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ := fun zy=>
    d.scalarEulerCompensated h n (scalarPastExtension n zy.1)+
      (zy.2-zy.1 ⟨n,by simp⟩+h*d.scalarEulerVariance ((n:ℝ)*h) h (zy.1 ⟨n,by simp⟩)/2)
  have hF : Measurable F := by
    have hm := d.scalarEulerCompensated_measurable h n
    have hp := scalarPastExtension_measurable n
    have hv := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
    dsimp [F]; fun_prop
  have he : (fun z : ℕ → ℝ=>F (frestrictLe n z,z (n+1)))=d.scalarEulerCompensated h (n+1) := by
    funext z
    dsimp only [F]
    rw [d.scalarEulerCompensated_past]
    simp only [frestrictLe_apply,scalarEulerCompensated,Finset.sum_range_succ,scalarEulerInnovation]
  have hi := (d.scalarEulerCompensated_memLp h hh μ₀ (n+1)).integrable (by norm_num)
  have hc := d.scalarEuler_condExp_next h μ₀ n F hF (by rwa [he])
  rw [he] at hc
  refine hc.trans (ae_of_all _ (fun z=>?_))
  dsimp only [F]
  rw [d.scalarEulerCompensated_past]
  simp only [frestrictLe_apply]
  rw [integral_add (integrable_const _)
    ((d.scalarEulerKernel_innovation_memLp _ h (z n)).integrable (by norm_num)),
    d.scalarEulerKernel_innovation_mean]
  simp

/-- A genuine L2 martingale, anchored at zero, for every initial probability. -/
theorem scalarEulerCompensated_martingale (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) :
    Martingale (d.scalarEulerCompensated h) (piLE (X:=fun _ : ℕ=>ℝ))
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  apply martingale_nat (d.scalarEulerCompensated_adapted h)
    (fun n=>(d.scalarEulerCompensated_memLp h hh μ₀ n).integrable (by norm_num))
  intro n
  exact (d.scalarEulerCompensated_condExp h hh μ₀ n).symm

end OriginalLSVCoefficientValues
end
end LSV
