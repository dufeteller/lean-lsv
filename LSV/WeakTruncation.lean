import LSV.WeakSquareProduct
import LSV.WeakDominatedTransfer

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section

def weakCut (ε s : ℝ) : ℝ := s/(1+ε*s^2)
def weakCutDeriv (ε s : ℝ) : ℝ := (1-ε*s^2)/(1+ε*s^2)^2

theorem weakCut_hasDerivAt (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (weakCut ε) (weakCutDeriv ε s) s := by
  have hn : 1+ε*s^2 ≠ 0 := ne_of_gt (by positivity)
  convert (hasDerivAt_id s).div
    ((hasDerivAt_const s (1 : ℝ)).add (((hasDerivAt_id s).pow 2).const_mul ε)) hn using 1
  · ext x; simp [weakCut]
  · dsimp [weakCutDeriv]; field_simp; ring

theorem weakCutDeriv_continuous (ε : ℝ) (hε : 0 < ε) : Continuous (weakCutDeriv ε) := by
  exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).div
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).pow 2)
    (fun s => ne_of_gt (sq_pos_of_pos (by positivity)))

theorem weakCut_bounds (ε : ℝ) (hε : 0 < ε) (s : ℝ) :
    |weakCut ε s| ≤ |s| ∧ |weakCut ε s| ≤ 1+1/ε := by
  have hd : 1 ≤ 1+ε*s^2 := by linarith [mul_nonneg hε.le (sq_nonneg s)]
  have hd0 : 0 < 1+ε*s^2 := by linarith
  have ha : |weakCut ε s| = |s|/(1+ε*s^2) := by simp [weakCut,abs_div,abs_of_pos hd0]
  rw [ha]
  constructor
  · exact div_le_self (abs_nonneg _) hd
  · apply (div_le_iff₀ hd0).mpr
    have hs : |s| ≤ 1+s^2 := by nlinarith [sq_nonneg (|s|-1),sq_abs s,abs_nonneg s]
    have he : (1+1/ε)*(1+ε*s^2) = 1+s^2+ε*s^2+1/ε := by field_simp; ring
    rw [he]
    linarith [mul_nonneg hε.le (sq_nonneg s),one_div_pos.mpr hε]

theorem weakCutDeriv_bound (ε : ℝ) (hε : 0 < ε) (s : ℝ) : |weakCutDeriv ε s| ≤ 1 := by
  have he : 0 ≤ ε*s^2 := mul_nonneg hε.le (sq_nonneg s)
  have hd : 0 < 1+ε*s^2 := by linarith
  have habs : |(1+ε*s^2)^2| = (1+ε*s^2)^2 := abs_of_nonneg (sq_nonneg _)
  rw [weakCutDeriv,abs_div,habs]
  apply (div_le_iff₀ (sq_pos_of_pos hd)).mpr
  have hn : |1-ε*s^2| ≤ 1+ε*s^2 := abs_le.mpr ⟨by linarith,by linarith⟩
  nlinarith [sq_nonneg (ε*s^2)]

theorem weakCut_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => weakCut (1/((n:ℝ)+1)) s) atTop (𝓝 s) := by
  have hh := (tendsto_const_nhds (x := s) (f := atTop)).div
    (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (s^2)))
    (by norm_num : (1 : ℝ)+0*s^2 ≠ 0)
  change Tendsto (fun n : ℕ => s/(1+1/((n:ℝ)+1)*s^2)) atTop (𝓝 (s/(1+0*s^2))) at hh
  simpa [weakCut] using hh

theorem weakCutDeriv_tendsto (s : ℝ) :
    Tendsto (fun n : ℕ => weakCutDeriv (1/((n:ℝ)+1)) s) atTop (𝓝 1) := by
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (s^2)
  have hh := ((tendsto_const_nhds (x := (1:ℝ)) (f := atTop)).sub ht).div ((tendsto_const_nhds.add ht).pow 2)
    (by norm_num : ((1 : ℝ)+0*s^2)^2 ≠ 0)
  change Tendsto (fun n : ℕ => (1-1/((n:ℝ)+1)*s^2)/(1+1/((n:ℝ)+1)*s^2)^2)
    atTop (𝓝 ((1-0*s^2)/(1+0*s^2)^2)) at hh
  simpa [weakCutDeriv] using hh

/-- All truncated functions and their actual weak derivatives are L1;
these are conclusions from the original fields, not new moment premises. -/
theorem weakCut_integrable (p D : (ℝ × ℝ) → ℝ)
    (hp : Integrable p volume) (hD : Integrable D volume) (ε : ℝ) (hε : 0 < ε) :
    Integrable (fun z => weakCut ε (p z)) volume ∧
      Integrable (fun z => weakCutDeriv ε (p z)*D z) volume := by
  have hc : Continuous (weakCut ε) := continuous_iff_continuousAt.mpr (fun s => (weakCut_hasDerivAt ε hε s).continuousAt)
  constructor
  · exact hp.abs.mono' (hc.comp_aestronglyMeasurable hp.aestronglyMeasurable)
      (ae_of_all _ (fun z => by simpa only [Real.norm_eq_abs] using (weakCut_bounds ε hε (p z)).1))
  · apply hD.abs.mono'
      (((weakCutDeriv_continuous ε hε).comp_aestronglyMeasurable hp.aestronglyMeasurable).mul hD.aestronglyMeasurable)
    exact ae_of_all _ (fun z => by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      nlinarith [mul_le_mul_of_nonneg_right (weakCutDeriv_bound ε hε (p z)) (abs_nonneg (D z))])
end
end LSV
