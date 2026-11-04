import LSV.Classical.ScalarJHolderBound
import LSV.Classical.OriginalConditionalMomentBudgets

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

theorem limitEntropyKField_slice_measurable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) :
    Measurable (fun x => S.limitEntropyKField L (t,x)) := by
  have hp : Measurable (fun z : ℝ × ℝ => L.density (t,z)) :=
    (Lp.stronglyMeasurable L.density).measurable.comp (measurable_const.prodMk measurable_id)
  have hv : Measurable (fun z : ℝ × ℝ => g.timeV (t,z)) :=
    hg.V.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hq : Measurable (fun x => g.q (t,x)) :=
    g.continuous_q.measurable.comp (measurable_const.prodMk measurable_id)
  exact ((conditionalMoment_measurable (ν := volume.restrict (Icc 0 g.initial.Ly))
    _ _ _ hp hv hq).mul (conditionalMoment_measurable _ _ _ hp hv.inv hq)).sub measurable_const

/-- The actual limiting J is controlled by the K-square and score-fourth
moments of the same density and scalar marginal. No fixed-torus supremum
of q or of its score enters the bound. -/
theorem actual_J_bound_from_moments (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t∈Icc 0 g.T)
    (lo hi D : ℝ) (hlo : 0<lo)
    (ha : ∀ x, lo≤g.a (t,x) ∧ g.a (t,x)≤hi)
    (hD : ∀ x, |partialY g.a (t,x)|≤D)
    (hK0 : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),0≤S.limitEntropyKField L (t,x))
    (hiK : Integrable (fun x=>g.q (t,x)*(S.limitEntropyKField L (t,x))^2)
      (volume.restrict (Icc 0 g.initial.Lx))) :
    Integrable (fun x=>S.limitEntropyJDensity L (t,x))
      (volume.restrict (Icc 0 g.initial.Lx)) ∧
    S.limitEntropyJSource L t ≤ (3*(D^2+hi^2)/lo)*
      ((∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(S.limitEntropyKField L (t,x))^2)^(1/(2:ℝ))*
      (2*(1+∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(g.qx (t,x)/g.q (t,x))^4))^(1/(2:ℝ))) := by
  let μ := volume.restrict (Icc 0 g.initial.Lx)
  let Q := fun x=>g.q (t,x)
  let K := fun x=>S.limitEntropyKField L (t,x)
  let σ := fun x=>g.qx (t,x)/g.q (t,x)
  let C := 3*(D^2+hi^2)/lo
  have hC : 0≤C := by dsimp [C]; positivity
  have hQ : Continuous Q := g.continuous_q.comp (continuous_const.prodMk continuous_id)
  have hσ : Continuous σ := (g.continuous_qx.comp (continuous_const.prodMk continuous_id)).div
    hQ (fun x=>(g.positive_q t ht x).ne')
  have hiQ : Integrable Q μ := hQ.integrableOn_Icc
  have his : Integrable (fun x=>Q x*(σ x)^4) μ := (hQ.mul (hσ.pow 4)).integrableOn_Icc
  have hQ0 : ∀ᵐ x ∂μ,0≤Q x := ae_of_all _ (fun x=>(g.positive_q t ht x).le)
  have hh := scalar_J_holder_bound Q K σ hQ.measurable
    (S.limitEntropyKField_slice_measurable hg L t) hσ.measurable hQ0 hK0 hiQ
    (g.mass_q t ht) hiK his
  have he (x : ℝ) : S.limitEntropyJDensity L (t,x)=
      Q x*((partialY g.a (t,x)+g.a (t,x)+g.a (t,x)*σ x)^2/g.a (t,x))*K x := by
    rw [limitEntropyJDensity,g.limitScalarJMultiplier_book_formula (t,x) ht]
    dsimp [Q,K,σ]
    ring
  have hjm : AEStronglyMeasurable (fun x=>S.limitEntropyJDensity L (t,x)) μ := by
    simp_rw [he]
    have hd : Measurable (fun x : ℝ => partialY g.a (t,x)) := (smooth_partialY g.a g.smooth_a).continuous.measurable.comp
      (measurable_const.prodMk measurable_id)
    have ham : Measurable (fun x : ℝ => g.a (t,x)) := g.smooth_a.continuous.measurable.comp (measurable_const.prodMk measurable_id)
    exact ((hQ.measurable.mul ((((hd.add ham).add (ham.mul hσ.measurable)).pow_const 2).div ham)).mul
      (S.limitEntropyKField_slice_measurable hg L t)).aestronglyMeasurable
  have hd : ∀ᵐ x ∂μ, ‖S.limitEntropyJDensity L (t,x)‖≤C*(Q x*(K x*(1+(σ x)^2))) := by
    filter_upwards [hK0,hQ0] with x hk hq
    rw [he,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (mul_nonneg hq (div_nonneg (sq_nonneg _) (g.positive_a t x).le)) hk)]
    have hb := scalar_price_multiplier_quadratic_bound (g.a (t,x)) (partialY g.a (t,x))
      (σ x) lo hi D hlo (ha x).1 (ha x).2 (hD x)
    dsimp only [C] at *
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hq) hk]
  have hji := (hh.1.const_mul C).mono' hjm hd
  refine ⟨hji,?_⟩
  have hle := integral_mono_ae hji (hh.1.const_mul C)
    (hd.mono (fun x hx=>(le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hx)))
  rw [integral_const_mul] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left hh.2 hC)

end ClassicalSelectedFiniteDensitySequence
end
end LSV
