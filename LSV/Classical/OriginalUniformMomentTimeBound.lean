import LSV.Classical.OriginalUniformGeneratorBudgets

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- An almost-everywhere bound on a genuinely integrable weak generator
controls all pairs of times, including both endpoints. -/
theorem weak_moment_closed_time_bound (T C : ℝ) (F D : ℝ → ℝ)
    (hi : IntegrableOn D (Icc 0 T) volume)
    (he : ∀ t∈Icc 0 T, F t-F 0=∫ u in 0..t, D u)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), |D t|≤C)
    (s t : ℝ) (hs : s∈Icc 0 T) (ht : t∈Icc 0 T) :
    |F t-F s|≤C*|t-s| := by
  have hint (u : ℝ) (hu : u∈Icc 0 T) : IntervalIntegrable D volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
      (hi.mono_set (fun x hx => ⟨hx.1,hx.2.trans hu.2⟩))
  have hd := intervalIntegral.integral_interval_sub_left (hint t ht) (hint s hs)
  have he' : F t-F s=∫ u in s..t, D u := by
    have ht' := he t ht
    have hs' := he s hs
    linarith
  rw [he']
  have hb' : ∀ᵐ u ∂volume, u∈Icc 0 T → |D u|≤C :=
    (ae_restrict_iff' measurableSet_Icc).mp hb
  have hbound : ∀ᵐ u ∂volume, u∈uIoc s t → ‖D u‖≤C := by
    filter_upwards [hb'] with u hu hst
    have h0 : 0≤min s t := le_min hs.1 ht.1
    have hT : max s t≤T := max_le hs.2 ht.2
    simpa only [Real.norm_eq_abs] using hu ⟨h0.trans hst.1.le,hst.2.trans hT⟩
  simpa only [Real.norm_eq_abs] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae hbound

namespace OriginalLSVCoefficientValues

/-- Uniform temporal modulus of all smooth moments of the actual
constructed nonlinear laws. C is independent of the torus, the selected
solution, the time pair, and the test (whose derivative budget is M). -/
theorem classical_actual_uniform_moment_time_bound (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0<lam)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ))
    (hi₀ : Integrable (fun z : ℝ × ℝ => Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ × ℝ))) :
    ∃ C : ℝ, 0≤C ∧ ∀ n : ℕ,
      let g := d.classicalScalarCurve hT n lam hlam.le μ₀
      let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
      ∀ S : ClassicalSelectedFiniteDensitySequence g, ∀ L : S.StrongDensityLimit,
      ∀ h : C(UnitAddTorus (Fin 2),ℝ),
      ContDiff ℝ ∞ (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) →
      ∀ M : ℝ, 0≤M →
      LSVGeneratorTestBound (fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)) M →
      ∀ s∈Icc 0 d.T, ∀ t∈Icc 0 d.T,
        |S.actualLawMoment hg L h t-S.actualLawMoment hg L h s|≤M*C*|t-s| := by
  obtain ⟨C,hC,hbudget⟩ := d.classical_actual_uniform_generator_budget hT lam hlam μ₀ hi₀
  refine ⟨C,hC,?_⟩
  intro n
  dsimp only
  intro S L h hh M hM hTest s hs t ht
  let g := d.classicalScalarCurve hT n lam hlam.le μ₀
  let hg := d.classicalScalarCurve_profile hT n lam hlam.le μ₀
  let φ := fun z => h (normalizedTorusPoint g.initial.Lx g.initial.Ly z)
  apply weak_moment_closed_time_bound d.T (M*C)
    (S.actualLawMoment hg L h) (S.actualLawGeneratorMoment hg L φ)
    (S.actualLawGeneratorMoment_integrable hg L φ hh)
    (S.actualLawMoment_initial_evolution hg L h hh) _ s t hs ht
  filter_upwards [hbudget n S L φ hh M hM hTest] with u hu
  exact abs_integral_le_integral_abs.trans hu.2

end OriginalLSVCoefficientValues
end
end LSV
