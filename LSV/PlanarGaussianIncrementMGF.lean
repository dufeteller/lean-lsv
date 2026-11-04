import LSV.PlanarGaussianTower
import LSV.PlanarGaussianExponential

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section

def planarWeightedIncrement (v : ℝ × ℝ) (w : ℕ → ℝ) (n : ℕ)
    (z : ℕ → ℝ × ℝ) : ℝ :=
  ∑k∈Finset.range n,w k*(v.1*((z (k+1)).1-(z k).1)+v.2*((z (k+1)).2-(z k).2))

theorem planarWeightedIncrement_measurable (v : ℝ × ℝ) (w : ℕ → ℝ) (n : ℕ) :
    Measurable (planarWeightedIncrement v w n) := by
  unfold planarWeightedIncrement
  fun_prop

def planarPastExtension (n : ℕ) (z : (i : Finset.Iic n) → ℝ × ℝ)
    (k : ℕ) : ℝ × ℝ :=
  if hk : k≤n then z ⟨k,Finset.mem_Iic.mpr hk⟩ else 0

theorem planarPastExtension_measurable (n : ℕ) : Measurable (planarPastExtension n) := by
  apply Measurable.of_eval
  intro k
  unfold planarPastExtension
  split_ifs <;> fun_prop

theorem planarWeightedIncrement_past (v : ℝ × ℝ) (w : ℕ → ℝ) (n : ℕ)
    (z : ℕ → ℝ × ℝ) :
    planarWeightedIncrement v w n (planarPastExtension n (frestrictLe n z))=
      planarWeightedIncrement v w n z := by
  apply Finset.sum_congr rfl
  intro k hk
  have hk':=Finset.mem_range.mp hk
  simp [planarPastExtension,show k≤n by omega,show k+1≤n by omega,frestrictLe_apply]

/-- A tower calculation for arbitrary deterministic weights and a fixed
projection of the same planar chain. It never uses moments of its initial
position. The one-step bound will be instantiated from integrated coefficients. -/
theorem planarGaussian_weighted_increment_mgf
    (d : ℕ → PlanarGaussianStep) (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (v : ℝ × ℝ) (cost : ℕ → ℝ → ℝ)
    (hb : ∀n z r,
      (∫⁻y,ENNReal.ofReal (Real.exp (r*(v.1*(y.1-z.1)+v.2*(y.2-z.2))))
        ∂(d n).kernel z)≤ENNReal.ofReal (Real.exp (cost n r)))
    (w : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    (∫⁻z,ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))
      ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)))≤
      ENNReal.ofReal (Real.exp (∑k∈Finset.range n,cost k (r*w k))) := by
  induction n with
  | zero => simp [planarWeightedIncrement]
  | succ n ih =>
    let F : ((i : Finset.Iic n) → ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun zy=>
      ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n (planarPastExtension n zy.1)))*
      ENNReal.ofReal (Real.exp ((r*w n)*(v.1*(zy.2.1-(zy.1 ⟨n,by simp⟩).1)+
        v.2*(zy.2.2-(zy.1 ⟨n,by simp⟩).2))))
    have hF : Measurable F := by
      have hp:=planarPastExtension_measurable n
      have hw:=planarWeightedIncrement_measurable v w n
      dsimp [F]
      fun_prop
    have he (z : ℕ → ℝ × ℝ) :
        ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w (n+1) z))=
          F (frestrictLe n z,z (n+1)) := by
      dsimp only [F]
      rw [planarWeightedIncrement_past]
      simp only [planarWeightedIncrement,Finset.sum_range_succ,frestrictLe_apply]
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [planarGaussian_lintegral_next d μ₀ n F hF]
    have he' (z : ℕ → ℝ × ℝ) :
        (∫⁻y,F (frestrictLe n z,y) ∂(d n).kernel (z n))≤
          ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))*
          ENNReal.ofReal (Real.exp (cost n (r*w n))) := by
      dsimp only [F]
      rw [planarWeightedIncrement_past]
      simp only [frestrictLe_apply]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul' le_rfl (hb n (z n) (r*w n))
    calc (∫⁻z,∫⁻y,F (frestrictLe n z,y) ∂(d n).kernel (z n)
          ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)))
        ≤∫⁻z,ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))*
          ENNReal.ofReal (Real.exp (cost n (r*w n)))
          ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)) := lintegral_mono he'
      _ = (∫⁻z,ENNReal.ofReal (Real.exp (r*planarWeightedIncrement v w n z))
          ∂(planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)))*
          ENNReal.ofReal (Real.exp (cost n (r*w n))) := by
            apply lintegral_mul_const
            exact (measurable_const.mul (planarWeightedIncrement_measurable v w n)).exp.ennreal_ofReal
      _ ≤ ENNReal.ofReal (Real.exp (∑k∈Finset.range n,cost k (r*w k)))*
          ENNReal.ofReal (Real.exp (cost n (r*w n))) := mul_le_mul' ih le_rfl
      _ = _ := by
        rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,Finset.sum_range_succ]

end
end LSV
