import LSV.ActualJointEntropyLimit
import LSV.ConditionalEntropyConvergence
open MeasureTheory Set Filter
open scoped Topology
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
/-- The conditional entropy convergence does not need an additional a.e.
density convergence premise: it follows from strong L1 and the square budget. -/
theorem conditional_entropy_from_strong_density
    (pn qn : ℕ → Ω → ℝ) (p q : Ω → ℝ) (C lo hi : ℝ)
    (hpn : ∀ n, Integrable (pn n) μ) (hp : Integrable p μ)
    (hsq : ∀ n, Integrable (fun x => (pn n x)^2) μ)
    (hC : 0 ≤ C) (hbound : ∀ n, (∫ x, (pn n x)^2 ∂μ) ≤ C)
    (hpos : ∀ n, ∀ᵐ x ∂μ, 0 ≤ pn n x)
    (hpL1 : Tendsto (fun n => ∫ x, |pn n x-p x| ∂μ) atTop (𝓝 0))
    (hqn : ∀ n, AEStronglyMeasurable (qn n) μ) (hq : AEStronglyMeasurable q μ)
    (hlo : 0 < lo) (hqb : ∀ n, ∀ᵐ x ∂μ, lo ≤ qn n x ∧ qn n x ≤ hi)
    (hqae : ∀ᵐ x ∂μ, Tendsto (fun n => qn n x) atTop (𝓝 (q x))) :
    Integrable (fun x => p x*Real.log (p x/q x)) μ ∧
    Tendsto (fun n => ∫ x, |pn n x*Real.log (pn n x/qn n x)-p x*Real.log (p x/q x)| ∂μ)
      atTop (𝓝 0) := by
  have hqb' : ∀ᵐ x ∂μ, lo ≤ q x ∧ q x ≤ hi := by
    filter_upwards [ae_all_iff.mpr hqb,hqae] with x hx ht
    exact ⟨ge_of_tendsto ht (Eventually.of_forall (fun n => (hx n).1)),
      le_of_tendsto ht (Eventually.of_forall (fun n => (hx n).2))⟩
  have he := entropy_vitali_from_strong_density μ pn p C hpn hp hsq hC hbound hpos hpL1
  let B := |Real.log lo|+|Real.log hi|
  have hlogn (n : ℕ) : AEStronglyMeasurable (fun x => Real.log (qn n x)) μ := (Real.measurable_log.comp_aemeasurable (hqn n).aemeasurable).aestronglyMeasurable
  have hlog : AEStronglyMeasurable (fun x => Real.log (q x)) μ := (Real.measurable_log.comp_aemeasurable hq.aemeasurable).aestronglyMeasurable
  have hlogb (n : ℕ) : ∀ᵐ x ∂μ, |Real.log (qn n x)| ≤ B :=
    (hqb n).mono (fun x hx => log_abs_bound _ _ _ hlo hx)
  have hlogt : ∀ᵐ x ∂μ, Tendsto (fun n => Real.log (qn n x)) atTop (𝓝 (Real.log (q x))) := by
    filter_upwards [hqae,hqb'] with x ht hb
    exact (Real.continuousAt_log (ne_of_gt (lt_of_lt_of_le hlo hb.1))).tendsto.comp ht
  have hw := bounded_multiplier_L1 pn (fun n x => Real.log (qn n x)) p (fun x => Real.log (q x)) B
    hpn hp hlogn hlog (by dsimp [B]; positivity) hlogb hlogt hpL1
  have hprod : Integrable (fun x => p x*Real.log (q x)) μ := by
    simpa only [mul_comm] using hw.1
  have hilim : Integrable (fun x => p x*Real.log (p x/q x)) μ := by
    apply (he.1.sub hprod).congr
    filter_upwards [hqb'] with x hx
    exact (conditional_entropy_integrand (p x) (q x) (lt_of_lt_of_le hlo hx.1)).symm
  refine ⟨hilim,?_⟩
  have hwn (n : ℕ) : Integrable (fun x => pn n x*Real.log (qn n x)) μ :=
    (hpn n).mul_bdd (hlogn n) (by simpa only [Real.norm_eq_abs] using hlogb n)
  have hen (n : ℕ) : Integrable (fun x => pn n x*Real.log (pn n x)) μ := by
    have hu := subquadratic_uniformIntegrable pn (fun z => z*Real.log z) C
      (fun n => (hpn n).aestronglyMeasurable) hsq hC hbound hpos
      Real.continuous_mul_log mulLog_subquadratic
    exact memLp_one_iff_integrable.mp (hu.memLp n)
  have hn (n : ℕ) : Integrable (fun x => pn n x*Real.log (pn n x/qn n x)) μ := by
    apply ((hen n).sub (hwn n)).congr
    filter_upwards [hqb n] with x hx
    exact (conditional_entropy_integrand _ _ (lt_of_lt_of_le hlo hx.1)).symm
  have hb (n : ℕ) : (∫ x, |pn n x*Real.log (pn n x/qn n x)-p x*Real.log (p x/q x)| ∂μ) ≤
      (∫ x, |pn n x*Real.log (pn n x)-p x*Real.log (p x)| ∂μ)+
      (∫ x, |Real.log (qn n x)*pn n x-Real.log (q x)*p x| ∂μ) := by
    have h₁ : Integrable (fun x => |pn n x*Real.log (pn n x)-p x*Real.log (p x)|) μ := ((hen n).sub he.1).abs
    have h₂ : Integrable (fun x => |Real.log (qn n x)*pn n x-Real.log (q x)*p x|) μ := by
      simpa only [Pi.sub_apply,mul_comm] using ((hwn n).sub hprod).abs
    rw [← integral_add h₁ h₂]
    apply integral_mono_ae ((hn n).sub hilim).abs (h₁.add h₂)
    filter_upwards [hqb n,hqb'] with x hx hy
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [conditional_entropy_integrand _ _ (lt_of_lt_of_le hlo hx.1),
      conditional_entropy_integrand _ _ (lt_of_lt_of_le hlo hy.1)]
    let u := pn n x*Real.log (pn n x)-p x*Real.log (p x)
    let v := pn n x*Real.log (qn n x)-p x*Real.log (q x)
    have heL : (pn n x*Real.log (pn n x)-pn n x*Real.log (qn n x))-
        (p x*Real.log (p x)-p x*Real.log (q x)) = u+(-v) := by dsimp [u,v]; ring
    have heR : Real.log (qn n x)*pn n x-Real.log (q x)*p x = v := by dsimp [v]; ring
    change |(pn n x*Real.log (pn n x)-pn n x*Real.log (qn n x))-
      (p x*Real.log (p x)-p x*Real.log (q x))| ≤ |u|+|Real.log (qn n x)*pn n x-Real.log (q x)*p x|
    rw [heL,heR]
    simpa only [abs_neg] using abs_add_le u (-v)
  exact squeeze_zero (fun n => integral_nonneg (fun x => abs_nonneg _)) hb
    (by simpa using he.2.add hw.2)


end
end LSV
