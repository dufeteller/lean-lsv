import LSV.ScalarConstructedOccupation
import LSV.SelectedDensitySquareBudget

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Fatou transfers a square budget to the same strong L1 limit. The a.e.
subsequence is extracted here, rather than postulated as new input. -/
theorem square_budget_of_strong_L1 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (fn : ℕ → Ω → ℝ) (f : Ω → ℝ) (C : ℝ)
    (hi : ∀ n, Integrable (fn n) μ) (hf : Integrable f μ)
    (hs : ∀ n, Integrable (fun x => (fn n x)^2) μ)
    (hb : ∀ n, (∫ x, (fn n x)^2 ∂μ)≤C)
    (hc : Tendsto (fun n => ∫ x, |fn n x-f x| ∂μ) atTop (𝓝 0)) :
    Integrable (fun x => (f x)^2) μ ∧ (∫ x, (f x)^2 ∂μ)≤C := by
  obtain ⟨k,_,hk⟩ := exists_subsequence_ae_of_L1 fn f hi hf hc
  have hn : ∀ᵐ x ∂μ, 0≤(f x)^2 := ae_of_all _ (fun _ => sq_nonneg _)
  have hm := hf.aestronglyMeasurable.pow 2
  have he : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ)≤ENNReal.ofReal C := by
    have ht : ∀ᵐ x ∂μ, Tendsto (fun n => ENNReal.ofReal ((fn (k n) x)^2))
        atTop (𝓝 (ENNReal.ofReal ((f x)^2))) :=
      hk.mono (fun _ hx => ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 2))
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((fn (k n) x)^2)) atTop ∂μ :=
        lintegral_congr_ae (ht.mono (fun _ hx => hx.liminf_eq.symm))
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((fn (k n) x)^2) ∂μ) atTop :=
        lintegral_liminf_le' (fun n => (hs (k n)).aemeasurable.ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
        apply liminf_le_of_frequently_le'
        apply Frequently.of_forall
        intro n
        rw [← ofReal_integral_eq_lintegral_ofReal (hs (k n))
          (ae_of_all _ (fun _ => sq_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hb (k n))
  have hfi : Integrable (fun x => (f x)^2) μ := by
    refine ⟨hm,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hfi,?_⟩
  have hC : 0≤C := (integral_nonneg (fun _ => sq_nonneg (fn 0 _))).trans (hb 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hn] at he
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp he

/-- Jensen's square inequality, proved by integrating the nonnegative variance. -/
theorem probability_integral_square_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hi : Integrable f μ) (hs : Integrable (fun x => (f x)^2) μ) :
    (∫ x, f x ∂μ)^2≤∫ x, (f x)^2 ∂μ := by
  let m := ∫ x, f x ∂μ
  have he : (∫ x, (f x-m)^2 ∂μ)=(∫ x, (f x)^2 ∂μ)-m^2 := by
    simp_rw [sub_sq]
    have hsub : Integrable (fun x => (f x)^2-2*f x*m) μ := hs.sub ((hi.const_mul 2).mul_const m)
    have hmul : Integrable (fun x => 2*f x*m) μ := (hi.const_mul 2).mul_const m
    rw [integral_add hsub (integrable_const _),
      integral_sub hs hmul,integral_mul_const,integral_const_mul]
    simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
    dsimp [m]
    ring
  have hn : 0≤∫ x, (f x-m)^2 ∂μ := integral_nonneg (fun x => sq_nonneg (f x-m))
  rw [he] at hn
  linarith

/-- Integrating out a probability coordinate contracts the space-time square
budget. In the scalar construction that coordinate has length one. -/
theorem lastCoordinateMarginal_square_budget (μt μx μy : Measure ℝ)
    [SFinite μt] [IsProbabilityMeasure μx] [SFinite μy]
    (p : ℝ × (ℝ × ℝ) → ℝ) (hi : Integrable p (μt.prod (μx.prod μy)))
    (hs : Integrable (fun w => (p w)^2) (μt.prod (μx.prod μy))) :
    Integrable (fun ty => (lastCoordinateMarginal μx p ty)^2) (μt.prod μy) ∧
      (∫ ty, (lastCoordinateMarginal μx p ty)^2 ∂μt.prod μy)≤
        ∫ w, (p w)^2 ∂μt.prod (μx.prod μy) := by
  have hr := lastCoordinate_reassociation μt μx μy
  have hip := hr.integrable_comp_of_integrable hi
  have hsp := hr.integrable_comp_of_integrable hs
  have hb : (fun ty => (lastCoordinateMarginal μx p ty)^2) ≤ᵐ[μt.prod μy]
      lastCoordinateMarginal μx (fun w => (p w)^2) := by
    filter_upwards [hip.prod_right_ae,hsp.prod_right_ae] with ty ht hts
    exact probability_integral_square_le μx _ ht hts
  have hsi := lastCoordinateMarginal_integrable μt μx μy _ hs
  have hqi : Integrable (fun ty => (lastCoordinateMarginal μx p ty)^2) (μt.prod μy) :=
    hsi.mono' ((lastCoordinateMarginal_integrable μt μx μy p hi).aestronglyMeasurable.pow 2)
      (hb.mono (fun _ hx => by simpa only [Real.norm_eq_abs,abs_pow,sq_abs] using hx))
  refine ⟨hqi,?_⟩
  exact (integral_mono_ae hqi hsi hb).trans_eq
    (lastCoordinateMarginal_integral μt μx μy _ hs)

namespace SmoothPeriodicScalarInput

/-- An actual L2 space-time bound for the already constructed scalar density,
derived from the finite family. Its constant is for this fixed torus. -/
theorem weakDensity_square_budget (d : SmoothPeriodicScalarInput) :
    ∃ C : ℝ, 0≤C ∧
      Integrable (fun ty => (d.weakDensity ty)^2)
        (volume.prod (volume.restrict (Icc 0 d.L))) ∧
      (∫ ty, (d.weakDensity ty)^2 ∂volume.prod (volume.restrict (Icc 0 d.L)))≤C := by
  obtain ⟨C,hC,hb⟩ := d.selectedSequence.density_square_uniform_budget
  have hp := square_budget_of_strong_L1 _
    (fun j => d.selectedSequence.density (d.selectedLimit.index j)) d.selectedLimit.density C
    (fun j => d.selectedSequence.density_integrable _) (L1.integrable_coeFn d.selectedLimit.density)
    (fun j => (hb _).1) (fun j => (hb _).2)
    (d.selectedSequence.density_limit_L1_integral _ _ d.selectedLimit.strong)
  let : IsProbabilityMeasure (volume.restrict (Icc (0:ℝ) 1)) := ⟨by simp⟩
  have hq := lastCoordinateMarginal_square_budget volume (volume.restrict (Icc (0:ℝ) 1))
    (volume.restrict (Icc 0 d.L)) d.selectedLimit.density
    (L1.integrable_coeFn d.selectedLimit.density) hp.1
  exact ⟨C,hC,hq.1,hq.2.trans hp.2⟩

end SmoothPeriodicScalarInput
end
end LSV
