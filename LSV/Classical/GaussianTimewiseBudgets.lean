import LSV.Classical.GaussianWeightedBudgets
import LSV.Classical.FactorEnvelopeScalarMoments

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Borel factor tests of the same actual law are identified with the same
occupation density, almost everywhere in time. Spatial integrability is
proved from the finite law moment, not supplied for the density. -/
theorem factorLaw_joint_moment_timewise (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (U : ℝ × ℝ → ℝ) (hU : Measurable U)
    (hU0 : ∀ w, 0 ≤ U w)
    (hi : ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z => U (t,circleFactorRepresentative g (z 1)))
        (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))) :
    ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z => L.density (t,z)*U (t,z.2))
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z, L.density (t,z)*U (t,z.2) ∂rectangleMeasure g.initial.Lx g.initial.Ly) =
        ∫ z, U (t,circleFactorRepresentative g (z 1))
          ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
  have he := S.factorLaw_physical_envelope_timewise hg L
    (fun w => ENNReal.ofReal (U w)) hU.ennreal_ofReal
  have hp := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  have hr : Measurable (circleFactorRepresentative g) := measurable_const.mul
    (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1:ℝ) 0).measurable)
  filter_upwards [he,hp,hi] with t het hpt hit
  have hm : Measurable (fun z => U (t,circleFactorRepresentative g z)) :=
    hU.comp (measurable_const.prodMk hr)
  have heLaw := S.torusFactorLaw_lintegral hg L t
    (fun z => ENNReal.ofReal (U (t,circleFactorRepresentative g z))) hm.ennreal_ofReal
  have hWm : AEStronglyMeasurable (fun z => L.density (t,z)*U (t,z.2))
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    ((Lp.stronglyMeasurable L.density).comp_measurable
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (hU.comp (measurable_const.prodMk measurable_snd)).aestronglyMeasurable
  have hW0 : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      0 ≤ L.density (t,z)*U (t,z.2) :=
    hpt.mono (fun z hz => mul_nonneg hz (hU0 _))
  have hlin : (∫⁻ z, ENNReal.ofReal (L.density (t,z)*U (t,z.2))
      ∂rectangleMeasure g.initial.Lx g.initial.Ly) =
      ∫⁻ z, ENNReal.ofReal (U (t,circleFactorRepresentative g (z 1)))
        ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
    refine (lintegral_congr_ae ?_).trans (het.symm.trans heLaw)
    filter_upwards [hpt] with z hz
    exact ENNReal.ofReal_mul hz
  have hnLaw : ∀ z : UnitAddTorus (Fin 2), 0 ≤ U (t,circleFactorRepresentative g (z 1)) :=
    fun z => hU0 _
  have hfinite := (ofReal_integral_eq_lintegral_ofReal hit (ae_of_all _ hnLaw)).symm
  have hWi : Integrable (fun z => L.density (t,z)*U (t,z.2))
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    (lintegral_ofReal_ne_top_iff_integrable hWm hW0).mp
      ((hlin.trans hfinite).trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hWi,?_⟩
  have hh := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hWi hW0).trans (hlin.trans hfinite))
  simpa only [ENNReal.toReal_ofReal (integral_nonneg_of_ae hW0),
    ENNReal.toReal_ofReal (integral_nonneg hnLaw)] using hh

end ClassicalSelectedFiniteDensitySequence
namespace OriginalLSVCoefficientValues

/-- Uniform Gaussian moments of the actual density at almost every time.
This is stronger than the integrated occupation bound and is the version
needed in conditional Holder estimates and entropy coercivity. -/
theorem classical_actual_uniform_gaussian_timewise (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ κ B : ℝ, 0 < κ ∧ 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
      Integrable (fun z => L.density (t,z)*Real.exp (κ*(z.2-g.initial.Ly/2)^2))
        (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
      (∫ z, L.density (t,z)*Real.exp (κ*(z.2-g.initial.Ly/2)^2)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly) ≤ B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian hT lam hlam μ₀ hi₀
  refine ⟨κ,B,hκ,hB,?_⟩
  intro n
  dsimp only
  intro S L
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  have hslice := (hbudget n S L).1
  have hi : ∀ᵐ t ∂compactTimeMeasure g.T,
      Integrable (fun z => Real.exp (κ*(ClassicalSelectedFiniteDensitySequence.circleFactorRepresentative g (z 1)-g.initial.Ly/2)^2))
        (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hslice t ht).1
  have he := S.factorLaw_joint_moment_timewise hg L
    (fun w => Real.exp (κ*(w.2-g.initial.Ly/2)^2)) (by fun_prop)
    (fun _ => (Real.exp_pos _).le) hi
  filter_upwards [he,ae_restrict_mem measurableSet_Icc] with t ht htime
  exact ⟨ht.1,ht.2.trans_le (hslice t htime).2⟩

/-- The lower entropy bound can use this single centred second-moment
constant on all expanding tori. The original price requires no moment. -/
theorem classical_actual_uniform_factor_second_moment (d : OriginalLSVCoefficientValues)
    (hT : 0 < d.T) (lam : ℝ) (hlam : 0 < lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2))
      (μ₀ : Measure (ℝ × ℝ))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ᵐ t ∂compactTimeMeasure d.T,
        S.densityMoment L (fun z => (z.2-g.initial.Ly/2)^2) t ≤ B := by
  obtain ⟨κ,B,hκ,hB,hbudget⟩ := d.classical_actual_uniform_gaussian_timewise hT lam hlam μ₀ hi₀
  refine ⟨κ⁻¹*B,by positivity,?_⟩
  intro n
  dsimp only
  intro S L
  have hp := Measure.ae_ae_of_ae_prod (L.nonnegative.filter_mono (ae_mono S.occupationBase_le))
  filter_upwards [hbudget n S L,hp] with t ht hpt
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  have hm : AEStronglyMeasurable (fun z => (z.2-g.initial.Ly/2)^2*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly) :=
    (by fun_prop : Measurable (fun z : ℝ × ℝ => (z.2-g.initial.Ly/2)^2)).aestronglyMeasurable.mul
      ((Lp.stronglyMeasurable L.density).comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hd : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,
      ‖(z.2-g.initial.Ly/2)^2*L.density (t,z)‖ ≤
        κ⁻¹*(L.density (t,z)*Real.exp (κ*(z.2-g.initial.Ly/2)^2)) := by
    filter_upwards [hpt] with z hpz
    have hpoly : (z.2-g.initial.Ly/2)^2 ≤ κ⁻¹*Real.exp (κ*(z.2-g.initial.Ly/2)^2) := by
      have he := Real.add_one_le_exp (κ*(z.2-g.initial.Ly/2)^2)
      apply (mul_le_mul_iff_right₀ hκ).mp
      rw [mul_inv_cancel_left₀ hκ.ne']
      linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hpz)]
    nlinarith [mul_le_mul_of_nonneg_right hpoly hpz]
  have hi := (ht.1.const_mul κ⁻¹).mono' hm hd
  have hh := integral_mono_ae hi (ht.1.const_mul κ⁻¹)
    (hd.mono (fun z hz => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hz)))
  rw [integral_const_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ht.2 (inv_nonneg.mpr hκ.le))

end OriginalLSVCoefficientValues
end
end LSV
