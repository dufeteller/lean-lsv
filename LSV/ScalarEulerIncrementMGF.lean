import LSV.ScalarEulerMoments

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarWeightedIncrement (w : ℕ → ℝ) (n : ℕ) (z : ℕ → ℝ) : ℝ :=
  ∑ k∈Finset.range n,w k*(z (k+1)-z k)

theorem scalarWeightedIncrement_measurable (w : ℕ → ℝ) (n : ℕ) :
    Measurable (scalarWeightedIncrement w n) := by
  unfold scalarWeightedIncrement
  fun_prop

/-- Extending a finite history by zero is only a device for evaluating prefix observables. -/
def scalarPastExtension (n : ℕ) (z : (i : Finset.Iic n) → ℝ) (k : ℕ) : ℝ :=
  if hk : k≤n then z ⟨k,Finset.mem_Iic.mpr hk⟩ else 0

theorem scalarPastExtension_measurable (n : ℕ) : Measurable (scalarPastExtension n) := by
  apply Measurable.of_eval
  intro k
  unfold scalarPastExtension
  split_ifs <;> fun_prop

theorem scalarWeightedIncrement_past (w : ℕ → ℝ) (n : ℕ) (z : ℕ → ℝ) :
    scalarWeightedIncrement w n (scalarPastExtension n (frestrictLe n z))=
      scalarWeightedIncrement w n z := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_range.mp hk
  simp [scalarPastExtension,show k≤n by omega,show k+1≤n by omega,frestrictLe_apply]

namespace OriginalLSVCoefficientValues

/-- A tower formula on the actual trajectory probability; no Markov property is assumed. -/
theorem scalarEuler_lintegral_next (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ)
    (F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z,F (frestrictLe n z,z (n+1)) ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))=
      ∫⁻ z,∫⁻ y,F (frestrictLe n z,y) ∂d.scalarEulerKernel ((n:ℝ)*h) h (z n)
        ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := by
  have he := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _=>ℝ) (μ₀:=(μ₀ : Measure ℝ)) (κ:=d.scalarEulerHistoryKernel h) (a:=n)
  change (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map (frestrictLe n) ⊗ₘ
    d.scalarEulerHistoryKernel h n =
    (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map
      (fun z=>(frestrictLe n z,z (n+1))) at he
  rw [← lintegral_map hF (by fun_prop),← he,Measure.lintegral_compProd hF]
  rw [lintegral_map (hF.lintegral_kernel_prod_right' (κ:=d.scalarEulerHistoryKernel h n))
    (measurable_frestrictLe n)]
  rfl

theorem scalarEulerKernel_increment_exp_integrable (d : OriginalLSVCoefficientValues)
    (t h x r : ℝ) : Integrable (fun y=>Real.exp (r*(y-x))) (d.scalarEulerKernel t h x) := by
  have hi := (d.scalarEulerKernel_exp_integrable t h x r).const_mul (Real.exp (-r*x))
  convert hi using 1
  funext y
  rw [← Real.exp_add]
  congr 1
  ring

theorem scalarEulerKernel_increment_mgf (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x r : ℝ) :
    (∫⁻ y,ENNReal.ofReal (Real.exp (r*(y-x))) ∂d.scalarEulerKernel t h x)=
      ENNReal.ofReal (Real.exp ((r^2-r)/2*(h*d.scalarEulerVariance t h x))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (d.scalarEulerKernel_increment_exp_integrable t h x r)
    (ae_of_all _ (fun y=>(Real.exp_pos _).le))]
  have he : (fun y=>Real.exp (r*(y-x)))=(fun y=>Real.exp (-r*x)*Real.exp (r*y)) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  rw [he,integral_const_mul,d.scalarEulerKernel_exp_moment t h hh x r,← Real.exp_add]
  congr 2
  ring

theorem scalarEulerKernel_increment_mgf_bound (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x r : ℝ) :
    (∫⁻ y,ENNReal.ofReal (Real.exp (r*(y-x))) ∂d.scalarEulerKernel t h x)≤
      ENNReal.ofReal (Real.exp ((r^2+|r|)/2*(h*d.amax))) := by
  rw [d.scalarEulerKernel_increment_mgf t h hh x r]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hb := d.scalarEulerVariance_bounds t h hh x
  calc (r^2-r)/2*(h*d.scalarEulerVariance t h x)
      ≤(r^2+|r|)/2*(h*d.scalarEulerVariance t h x) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hh.le (d.amin_pos.le.trans hb.1))
        linarith [neg_le_abs r]
    _ ≤(r^2+|r|)/2*(h*d.amax) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb.2 hh.le)
      positivity

/-- A uniform exponential bound for arbitrary deterministic weighted increments.
It is independent of the initial law, which may have no moments. -/
theorem scalarEuler_weighted_increment_mgf (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (∫⁻ z,ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w n z))
      ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
      ENNReal.ofReal (Real.exp (∑ k∈Finset.range n,((r*w k)^2+|r*w k|)/2*(h*d.amax))) := by
  induction n with
  | zero => simp [scalarWeightedIncrement]
  | succ n ih =>
    let F : ((i : Finset.Iic n) → ℝ) × ℝ → ℝ≥0∞ := fun zy=>
      ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w n (scalarPastExtension n zy.1))) *
      ENNReal.ofReal (Real.exp ((r*w n)*(zy.2-zy.1 ⟨n,by simp⟩)))
    have hF : Measurable F := by
      have hp := scalarPastExtension_measurable n
      have hw := scalarWeightedIncrement_measurable w n
      dsimp [F]
      fun_prop
    have he (z : ℕ → ℝ) :
        ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w (n+1) z))=
          F (frestrictLe n z,z (n+1)) := by
      dsimp only [F]
      rw [scalarWeightedIncrement_past]
      simp only [scalarWeightedIncrement,Finset.sum_range_succ,frestrictLe_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [d.scalarEuler_lintegral_next h μ₀ n F hF]
    have he' (z : ℕ → ℝ) :
        (∫⁻ y,F (frestrictLe n z,y) ∂d.scalarEulerKernel ((n:ℝ)*h) h (z n))≤
          ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w n z))*
          ENNReal.ofReal (Real.exp (((r*w n)^2+|r*w n|)/2*(h*d.amax))) := by
      dsimp only [F]
      rw [scalarWeightedIncrement_past]
      simp only [frestrictLe_apply]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (d.scalarEulerKernel_increment_mgf_bound _ h hh (z n) (r*w n))
    calc (∫⁻ z,∫⁻ y,F (frestrictLe n z,y) ∂d.scalarEulerKernel ((n:ℝ)*h) h (z n)
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))
        ≤∫⁻ z,ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w n z))*
          ENNReal.ofReal (Real.exp (((r*w n)^2+|r*w n|)/2*(h*d.amax)))
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) := lintegral_mono he'
      _ = (∫⁻ z,ENNReal.ofReal (Real.exp (r*scalarWeightedIncrement w n z))
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))*
          ENNReal.ofReal (Real.exp (((r*w n)^2+|r*w n|)/2*(h*d.amax))) := by
            apply lintegral_mul_const
            exact (measurable_const.mul (scalarWeightedIncrement_measurable w n)).exp.ennreal_ofReal
      _ ≤ ENNReal.ofReal (Real.exp (∑ k∈Finset.range n,((r*w k)^2+|r*w k|)/2*(h*d.amax)))*
          ENNReal.ofReal (Real.exp (((r*w n)^2+|r*w n|)/2*(h*d.amax))) := mul_le_mul' ih le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,Finset.sum_range_succ]

end OriginalLSVCoefficientValues
end
end LSV
