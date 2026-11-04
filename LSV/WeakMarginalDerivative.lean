import LSV.WeakDominatedTransfer
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section

/-- Every scalar compact smooth test, with its actual derivative. -/
def scalarCompactTests := {β : ℝ → ℝ // ContDiff ℝ ∞ β ∧ HasCompactSupport β}
instance : CoeFun scalarCompactTests (fun _ => ℝ → ℝ) := ⟨fun β => β.val⟩

def marginalCutoff (n : ℕ) : ContDiffBump (0 : ℝ) where
  rIn := (n : ℝ)+1
  rOut := (n : ℝ)+2
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

def marginalTest (β : scalarCompactTests) (n : ℕ) : smoothCompactTests :=
  ⟨fun z => β z.1*marginalCutoff n z.2,
    (β.property.1.comp contDiff_fst).mul ((marginalCutoff n).contDiff.comp contDiff_snd), by
      apply HasCompactSupport.intro (β.property.2.prod (marginalCutoff n).hasCompactSupport)
      intro z hz
      by_cases hx : z.1 ∈ tsupport (β : ℝ → ℝ)
      · have hy : z.2 ∉ tsupport (marginalCutoff n : ℝ → ℝ) := fun hy => hz ⟨hx,hy⟩
        have h0 := Function.notMem_support.mp (fun h => hy (subset_closure h))
        simp only [h0,mul_zero]
      · have h0 := Function.notMem_support.mp (fun h => hx (subset_closure h))
        simp only [h0,zero_mul]⟩

theorem marginalTest_derivative (β : scalarCompactTests) (n : ℕ) (z : ℝ × ℝ) :
    smoothTestDerivative (1,0) (marginalTest β n) z = deriv (β : ℝ → ℝ) z.1*marginalCutoff n z.2 := by
  have hβ := (β.property.1.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have hχ := (((marginalCutoff n).contDiff (n := ⊤)).differentiable (by simp) z.2).hasFDerivAt.comp z hasFDerivAt_snd
  have hh := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A (1,0)) (hβ.mul hχ).fderiv
  change fderiv ℝ (fun z : ℝ × ℝ => β z.1*marginalCutoff n z.2) z (1,0) =
    β z.1*fderiv ℝ (marginalCutoff n) z.2 0+marginalCutoff n z.2*fderiv ℝ (β : ℝ → ℝ) z.1 1 at hh
  change fderiv ℝ (fun z : ℝ × ℝ => β z.1*marginalCutoff n z.2) z (1,0) = _
  simpa only [map_zero,mul_zero,zero_mul,zero_add,fderiv_apply_one_eq_deriv,mul_comm] using hh

theorem marginalCutoff_tendsto (y : ℝ) : Tendsto (fun n => marginalCutoff n y) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  have ht : ∀ᶠ n : ℕ in atTop, |y| < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |y|)
  filter_upwards [ht] with n hn
  symm
  apply (marginalCutoff n).one_of_mem_closedBall
  change dist y 0 ≤ (n : ℝ)+1
  simpa only [dist_zero_right,Real.norm_eq_abs] using (by linarith : |y| ≤ (n : ℝ)+1)

set_option maxHeartbeats 1200000 in
/-- Differentiation under the y integral follows from the original weak
x derivative, actual compact cutoffs and Fubini. No conditional-moment
 derivative identity is supplied as a premise. -/
theorem weak_marginal_derivative
    (F D : (ℝ × ℝ) → ℝ) (hF : Integrable F volume) (hD : Integrable D volume)
    (hw : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, F z*smoothTestDerivative (1,0) φ z)) :
    ∀ β : scalarCompactTests,
      (∫ x, (∫ y, D (x,y))*β x) = -(∫ x, (∫ y, F (x,y))*deriv (β : ℝ → ℝ) x) := by
  intro β
  have hβc := β.property.1.continuous
  have hβdc : Continuous (deriv (β : ℝ → ℝ)) :=
    β.property.1.continuous_deriv (by simp)
  obtain ⟨C,hC⟩ := β.property.2.exists_bound_of_continuous hβc
  obtain ⟨B,hB⟩ := (β.property.2.deriv).exists_bound_of_continuous hβdc
  have hbn : ∀ n, ∀ᵐ z ∂volume, |marginalCutoff n z.2*D z| ≤ |D z| := by
    intro n
    exact ae_of_all _ (fun z => by
      rw [abs_mul,abs_of_nonneg (marginalCutoff n).nonneg]
      have hh : marginalCutoff n z.2 ≤ 1 := (marginalCutoff n).le_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (abs_nonneg (D z)))
  have hfn : ∀ n, ∀ᵐ z ∂volume, |marginalCutoff n z.2*F z| ≤ |F z| := by
    intro n
    exact ae_of_all _ (fun z => by
      rw [abs_mul,abs_of_nonneg (marginalCutoff n).nonneg]
      have hh : marginalCutoff n z.2 ≤ 1 := (marginalCutoff n).le_one
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (abs_nonneg (F z)))
  have h1 := dominated_test_tendsto (fun n z => marginalCutoff n z.2*D z) D (fun z => |D z|)
    (fun z => β z.1)
    (fun n => (((marginalCutoff n).continuous.comp continuous_snd).aestronglyMeasurable).mul hD.aestronglyMeasurable)
    hD.abs hbn (ae_of_all _ (fun z => by simpa only [one_mul] using (marginalCutoff_tendsto z.2).mul_const (D z)))
    (hβc.comp continuous_fst).aestronglyMeasurable |C| (abs_nonneg _)
    (ae_of_all _ (fun z => (hC z.1).trans (le_abs_self _)))
  have h2 := (dominated_test_tendsto (fun n z => marginalCutoff n z.2*F z) F (fun z => |F z|)
    (fun z => deriv (β : ℝ → ℝ) z.1)
    (fun n => (((marginalCutoff n).continuous.comp continuous_snd).aestronglyMeasurable).mul hF.aestronglyMeasurable)
    hF.abs hfn (ae_of_all _ (fun z => by simpa only [one_mul] using (marginalCutoff_tendsto z.2).mul_const (F z)))
    (hβdc.comp continuous_fst).aestronglyMeasurable |B| (abs_nonneg _)
    (ae_of_all _ (fun z => (hB z.1).trans (le_abs_self _)))).neg
  have he (n : ℕ) : (∫ z, (marginalCutoff n z.2*D z)*β z.1) =
      -(∫ z, (marginalCutoff n z.2*F z)*deriv (β : ℝ → ℝ) z.1) := by
    have hh := hw (marginalTest β n)
    simp_rw [marginalTest_derivative] at hh
    change (∫ z, D z*(β z.1*marginalCutoff n z.2)) =
      -(∫ z, F z*(deriv (β : ℝ → ℝ) z.1*marginalCutoff n z.2)) at hh
    simpa only [mul_comm,mul_left_comm,mul_assoc] using hh
  rw [show (fun n => ∫ z, (marginalCutoff n z.2*D z)*β z.1) =
    (fun n => -(∫ z, (marginalCutoff n z.2*F z)*deriv (β : ℝ → ℝ) z.1)) from funext he] at h1
  have h := tendsto_nhds_unique h1 h2
  have hDi : Integrable (fun z => D z*β z.1) volume :=
    hD.mul_bdd (hβc.comp continuous_fst).aestronglyMeasurable (ae_of_all _ (fun z => hC z.1))
  have hFi : Integrable (fun z => F z*deriv (β : ℝ → ℝ) z.1) volume :=
    hF.mul_bdd (hβdc.comp continuous_fst).aestronglyMeasurable (ae_of_all _ (fun z => hB z.1))
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) from rfl] at h
  rw [integral_prod _ hDi,integral_prod _ hFi] at h
  simp_rw [integral_mul_const] at h
  exact h

/-- If the scalar marginal already has weak derivative qS, Fubini and
uniqueness of distributional derivatives identify the integrated joint
weak derivative with qS. The fiber centering identity is a conclusion,
not an independently assumed conditional formula. -/
theorem weak_marginal_score_identification
    (F D : (ℝ × ℝ) → ℝ) (hF : Integrable F volume) (hD : Integrable D volume)
    (hw : ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, F z*smoothTestDerivative (1,0) φ z))
    (q Q : ℝ → ℝ) (hm : (fun x => ∫ y, F (x,y)) =ᵐ[volume] q)
    (hQ : Integrable Q volume)
    (hqweak : ∀ β : scalarCompactTests, (∫ x, Q x*β x) = -(∫ x, q x*deriv (β : ℝ → ℝ) x)) :
    (fun x => ∫ y, D (x,y)) =ᵐ[volume] Q := by
  have hDi : Integrable (fun x => ∫ y, D (x,y)) volume := hD.integral_prod_left
  have hZ : Integrable (fun x => (∫ y, D (x,y))-Q x) volume := hDi.sub hQ
  have hz : ∀ᵐ x ∂volume, (∫ y, D (x,y))-Q x=0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hZ.locallyIntegrable
    intro g hg hk
    let β : scalarCompactTests := ⟨g,hg,hk⟩
    have h1 := weak_marginal_derivative F D hF hD hw β
    have h2 := hqweak β
    change (∫ x, (∫ y, D (x,y))*g x) = -(∫ x, (∫ y, F (x,y))*deriv g x) at h1
    change (∫ x, Q x*g x) = -(∫ x, q x*deriv g x) at h2
    have he : (∫ x, (∫ y, F (x,y))*deriv g x) = (∫ x, q x*deriv g x) := by
      apply integral_congr_ae
      filter_upwards [hm] with x hx
      exact congrArg (fun a : ℝ => a*deriv g x) hx
    rw [he] at h1
    obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hg.continuous
    have hi1 : Integrable (fun x => (∫ y, D (x,y))*g x) volume := hDi.mul_bdd hg.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hi2 : Integrable (fun x => Q x*g x) volume := hQ.mul_bdd hg.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hi : (∫ x, ((∫ y, D (x,y))-Q x)*g x) = 0 := by
      simp_rw [sub_mul]
      rw [integral_sub hi1 hi2]
      linarith
    simpa only [smul_eq_mul,mul_comm] using hi
  exact hz.mono (fun x hx => sub_eq_zero.mp hx)
end
end LSV
