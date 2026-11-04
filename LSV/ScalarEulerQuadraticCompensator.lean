import LSV.ScalarEulerCompensated

open MeasureTheory ProbabilityTheory Set Filter Preorder MeasureTheory.Filtration
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace LSV
noncomputable section

theorem integral_add_const_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ z,(c+f z)^2 ∂μ)=c^2+2*c*(∫ z,f z ∂μ)+(∫ z,(f z)^2 ∂μ) := by
  have hi := hf.integrable (by norm_num)
  have he : (fun z=>(c+f z)^2)=(fun z=>c^2+2*c*f z+(f z)^2) := by
    funext z; ring
  have hsum : Integrable (fun z=>c^2+2*c*f z) μ :=
    (integrable_const (c^2)).add (hi.const_mul (2*c))
  rw [he,integral_add hsum hf.integrable_sq,
    integral_add (integrable_const (c^2)) (hi.const_mul (2*c)),integral_const_mul]
  simp

namespace OriginalLSVCoefficientValues

theorem scalarEulerKernel_innovation_shifted_second (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x c : ℝ) :
    (∫ y,(c+(y-x+h*d.scalarEulerVariance t h x/2))^2 ∂d.scalarEulerKernel t h x)=
      c^2+h*d.scalarEulerVariance t h x := by
  rw [integral_add_const_sq _ _ (d.scalarEulerKernel_innovation_memLp t h x),
    d.scalarEulerKernel_innovation_mean,d.scalarEulerKernel_innovation_second t h hh]
  ring

def scalarEulerSquareCompensated (d : OriginalLSVCoefficientValues)
    (h : ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  (d.scalarEulerCompensated h n z)^2-d.scalarEulerBracket h n z

theorem scalarEulerSquareCompensated_integrable (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (d.scalarEulerSquareCompensated h n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) :=
  (d.scalarEulerCompensated_memLp h hh μ₀ n).integrable_sq.sub
    (d.scalarEulerBracket_integrable h hh μ₀ n)

theorem scalarEulerSquareCompensated_adapted (d : OriginalLSVCoefficientValues) (h : ℝ) :
    StronglyAdapted (piLE (X:=fun _ : ℕ=>ℝ)) (d.scalarEulerSquareCompensated h) := by
  intro n
  exact ((d.scalarEulerCompensated_adapted h n).pow 2).sub (d.scalarEulerBracket_adapted h n)

theorem scalarEulerSquareCompensated_condExp (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    condExp (piLE (X:=fun _ : ℕ=>ℝ) n)
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) (d.scalarEulerSquareCompensated h (n+1))
      =ᵐ[(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))] d.scalarEulerSquareCompensated h n := by
  let F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ := fun zy=>
    (d.scalarEulerCompensated h n (scalarPastExtension n zy.1)+
      (zy.2-zy.1 ⟨n,by simp⟩+h*d.scalarEulerVariance ((n:ℝ)*h) h (zy.1 ⟨n,by simp⟩)/2))^2-
    (d.scalarEulerBracket h n (scalarPastExtension n zy.1)+
      h*d.scalarEulerVariance ((n:ℝ)*h) h (zy.1 ⟨n,by simp⟩))
  have hF : Measurable F := by
    have hm := d.scalarEulerCompensated_measurable h n
    have ha := d.scalarEulerBracket_measurable h n
    have hp := scalarPastExtension_measurable n
    have hv := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
    dsimp [F]; fun_prop
  have he : (fun z : ℕ → ℝ=>F (frestrictLe n z,z (n+1)))=d.scalarEulerSquareCompensated h (n+1) := by
    funext z
    dsimp only [F]
    rw [d.scalarEulerCompensated_past,d.scalarEulerBracket_past]
    simp only [frestrictLe_apply,scalarEulerSquareCompensated,scalarEulerCompensated,
      scalarEulerBracket,Finset.sum_range_succ,scalarEulerInnovation]
  have hi := d.scalarEulerSquareCompensated_integrable h hh μ₀ (n+1)
  have hc := d.scalarEuler_condExp_next h μ₀ n F hF (by rwa [he])
  rw [he] at hc
  refine hc.trans (ae_of_all _ (fun z=>?_))
  dsimp only [F]
  rw [d.scalarEulerCompensated_past,d.scalarEulerBracket_past]
  simp only [frestrictLe_apply]
  have hsq : Integrable (fun y=>(d.scalarEulerCompensated h n z+
      (y-z n+h*d.scalarEulerVariance ((n:ℝ)*h) h (z n)/2))^2)
      (d.scalarEulerKernel ((n:ℝ)*h) h (z n)) :=
    ((memLp_const (d.scalarEulerCompensated h n z)).add
      (d.scalarEulerKernel_innovation_memLp ((n:ℝ)*h) h (z n))).integrable_sq
  rw [integral_sub hsq (integrable_const (d.scalarEulerBracket h n z+
      h*d.scalarEulerVariance ((n:ℝ)*h) h (z n))),
    d.scalarEulerKernel_innovation_shifted_second _ h hh]
  simp only [integral_const,probReal_univ,one_smul,scalarEulerSquareCompensated]
  ring

/-- M_n^2-A_n is a genuine martingale for the constructed Euler law.
This identifies the predictable quadratic compensator at the discrete level. -/
theorem scalarEulerSquareCompensated_martingale (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) :
    Martingale (d.scalarEulerSquareCompensated h) (piLE (X:=fun _ : ℕ=>ℝ))
      (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  apply martingale_nat (d.scalarEulerSquareCompensated_adapted h)
    (d.scalarEulerSquareCompensated_integrable h hh μ₀)
  intro n
  exact (d.scalarEulerSquareCompensated_condExp h hh μ₀ n).symm

/-- The variance compensator is exactly a sum of integrals of the original
variance, rather than values sampled at a Borel time. -/
theorem scalarEulerBracket_integrated_coefficient (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (n : ℕ) (z : ℕ → ℝ) :
    d.scalarEulerBracket h n z=
      ∑ k∈Finset.range n,∫ s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),
        extendedFactorDiffusion d.T d.amin d.a (s,z k) := by
  apply Finset.sum_congr rfl
  intro k hk
  convert scalarTimeAverage_mul (extendedFactorDiffusion d.T d.amin d.a)
    ((k:ℝ)*h) h (z k) hh.ne' using 1 <;> congr 2 <;> ring

/-- Exact second moment and the common time-horizon bound; no moment of the
initial coordinate is used, since the martingale starts at zero. -/
theorem scalarEulerCompensated_second_moment (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    (∫ z,(d.scalarEulerCompensated h n z)^2
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=
        ∫ z,d.scalarEulerBracket h n z ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) ∧
    (∫ z,(d.scalarEulerCompensated h n z)^2
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤(n:ℝ)*h*d.amax := by
  have hc := (d.scalarEulerSquareCompensated_martingale h hh μ₀).condExp_ae_eq
    (show 0≤n from Nat.zero_le n)
  have he := integral_congr_ae hc
  rw [integral_condExp (piLE.le 0)] at he
  have hz : d.scalarEulerSquareCompensated h 0=(fun _=>0) := by
    funext z; simp [scalarEulerSquareCompensated,scalarEulerCompensated,scalarEulerBracket]
  rw [hz,integral_zero] at he
  change (∫ z,(d.scalarEulerCompensated h n z)^2-d.scalarEulerBracket h n z
    ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=0 at he
  rw [integral_sub (d.scalarEulerCompensated_memLp h hh μ₀ n).integrable_sq
    (d.scalarEulerBracket_integrable h hh μ₀ n),sub_eq_zero] at he
  refine ⟨he,?_⟩
  rw [he]
  have hb := integral_mono_ae (d.scalarEulerBracket_integrable h hh μ₀ n)
    (integrable_const ((n:ℝ)*h*d.amax))
    (ae_of_all _ (fun z=>(d.scalarEulerBracket_bounds h hh n z).2))
  simpa using hb

end OriginalLSVCoefficientValues
end
end LSV
