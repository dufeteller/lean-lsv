import LSV.ActualCalibratedFlux
import LSV.MarginalConvergence

open MeasureTheory Filter Set
namespace LSV
namespace Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

def moment (p V : X × Y → ℝ) (x : X) : ℝ := ∫ y, V (x,y)*p (x,y) ∂ν
def conditionalMoment (p V : X × Y → ℝ) (q : X → ℝ) (x : X) : ℝ := moment (ν := ν) p V x/q x
def flux (p V : X × Y → ℝ) (q : X → ℝ) (z : X × Y) : ℝ :=
  V z*p z/conditionalMoment (ν := ν) p V q z.1

/-- Strict positivity is needed only where the density is nonzero. Thus
zero extensions of BOTH density and coefficients are allowed. -/
theorem weighted_integral_positive
    (p V : Y → ℝ) (hp0 : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hV : ∀ᵐ y ∂ν, p y ≠ 0 → 0 < V y)
    (hVp : Integrable (fun y => V y*p y) ν) (hm : 0 < ∫ y, p y ∂ν) :
    0 < ∫ y, V y*p y ∂ν := by
  have h0 : ∀ᵐ y ∂ν, 0 ≤ V y*p y := by
    filter_upwards [hp0,hV] with y hy hv
    by_cases hz : p y=0
    · simp [hz]
    · exact mul_nonneg (hv hz).le hy
  apply lt_of_le_of_ne (integral_nonneg_of_ae h0)
  intro he
  have hz := (integral_eq_zero_iff_of_nonneg_ae h0 hVp).mp he.symm
  have hpz : p =ᵐ[ν] (fun _ => 0) := by
    filter_upwards [hz,hV] with y hy hv
    by_contra hpz
    exact hpz ((mul_eq_zero.mp hy).resolve_left (ne_of_gt (hv hpz)))
  have hmass : (∫ y, p y ∂ν)=0 := by rw [integral_congr_ae hpz]; simp
  linarith

/-- Exact calibration with a NONNEGATIVE marginal. The q=0 branch is proved
explicitly and requires no artificial positive exterior density. All quantities
are genuine joint/fiber integrals on an arbitrary product space, including
((time,price),factor). -/
theorem integrable_flux_nonnegative_marginal
    (p V : X × Y → ℝ) (q : X → ℝ)
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z)
    (hV : ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → 0 < V z)
    (hVp : Integrable (fun z => V z*p z) (μ.prod ν))
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q) :
    Integrable (flux (ν := ν) p V q) (μ.prod ν) ∧
      ((fun x => ∫ y, flux (ν := ν) p V q (x,y) ∂ν) =ᵐ[μ] q) ∧
      (∀ᵐ z ∂μ.prod ν, 0 ≤ flux (ν := ν) p V q z) ∧
      (∫ z, flux (ν := ν) p V q z ∂μ.prod ν) = ∫ z, p z ∂μ.prod ν := by
  have hqi : Integrable q μ := hp.integral_prod_left.congr hm
  have hAi : Integrable (moment (ν := ν) p V) μ := hVp.integral_prod_left
  have hMm := ae_real_div hAi.aestronglyMeasurable hqi.aestronglyMeasurable
  have hFm : AEStronglyMeasurable (flux (ν := ν) p V q) (μ.prod ν) :=
    ae_real_div hVp.aestronglyMeasurable hMm.comp_fst
  have hq0 : ∀ᵐ x ∂μ, 0 ≤ q x := by
    filter_upwards [hm,Measure.ae_ae_of_ae_prod hp0] with x hx hp0x
    change (∫ y, p (x,y) ∂ν)=q x at hx
    rw [← hx]
    exact integral_nonneg_of_ae hp0x
  have hN0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ V z*p z := by
    filter_upwards [hp0,hV] with z hpz hvz
    by_cases hz : p z=0
    · simp [hz]
    · exact mul_nonneg (hvz hz).le hpz
  have hA0 : ∀ᵐ x ∂μ, 0 ≤ moment (ν := ν) p V x :=
    (Measure.ae_ae_of_ae_prod hN0).mono (fun x hx => integral_nonneg_of_ae hx)
  have hM0 : ∀ᵐ x ∂μ, 0 ≤ conditionalMoment (ν := ν) p V q x := by
    filter_upwards [hq0,hA0] with x hx hy
    exact div_nonneg hy hx
  have hM0lift : ∀ᵐ z ∂μ.prod ν, 0 ≤ conditionalMoment (ν := ν) p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hM0
  have hF0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ flux (ν := ν) p V q z := by
    filter_upwards [hN0,hM0lift] with z hz hMz
    exact div_nonneg hz hMz
  have hfiber : ∀ᵐ x ∂μ, Integrable (fun y => flux (ν := ν) p V q (x,y)) ν := by
    filter_upwards [hVp.prod_right_ae] with x hx
    exact hx.div_const (conditionalMoment (ν := ν) p V q x)
  have hmass : (fun x => ∫ y, flux (ν := ν) p V q (x,y) ∂ν) =ᵐ[μ] q := by
    filter_upwards [hm,hq0,hVp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
      Measure.ae_ae_of_ae_prod hV] with x hx hqx hVpi hp0x hVx
    by_cases hqz : q x=0
    · simp [flux,conditionalMoment,hqz]
    · have hqp : 0 < q x := lt_of_le_of_ne hqx (Ne.symm hqz)
      have hpm : 0 < ∫ y, p (x,y) ∂ν := by
        change (∫ y, p (x,y) ∂ν)=q x at hx
        rw [hx]; exact hqp
      have hAn : moment (ν := ν) p V x ≠ 0 :=
        ne_of_gt (weighted_integral_positive (fun y => p (x,y)) (fun y => V (x,y)) hp0x hVx hVpi hpm)
      change (∫ y, V (x,y)*p (x,y)/conditionalMoment (ν := ν) p V q x ∂ν)=q x
      rw [integral_div]
      change moment (ν := ν) p V x/(moment (ν := ν) p V x/q x)=q x
      field_simp
  have hnorm : (fun x => ∫ y, ‖flux (ν := ν) p V q (x,y)‖ ∂ν) =ᵐ[μ] q := by
    filter_upwards [hmass,Measure.ae_ae_of_ae_prod hF0] with x hx h0
    rw [← hx]
    apply integral_congr_ae
    exact h0.mono (fun y hy => by simp only [Real.norm_eq_abs,abs_of_nonneg hy])
  have hnormi : Integrable (fun x => ∫ y, ‖flux (ν := ν) p V q (x,y)‖ ∂ν) μ :=
    hqi.congr hnorm.symm
  have hFi : Integrable (flux (ν := ν) p V q) (μ.prod ν) :=
    (integrable_prod_iff hFm).mpr ⟨hfiber,hnormi⟩
  refine ⟨hFi,hmass,hF0,?_⟩
  rw [integral_prod _ hFi,integral_prod _ hp]
  exact integral_congr_ae (hmass.trans hm.symm)

/-- Positive limiting marginal implies a positive ACTUAL conditional
moment. Approximate marginals in the preceding theorem may still vanish. -/
theorem conditional_moment_positive
    (p V : X × Y → ℝ) (q : X → ℝ)
    (hp0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z)
    (hV : ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → 0 < V z)
    (hVp : Integrable (fun z => V z*p z) (μ.prod ν))
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q) (hq : ∀ᵐ x ∂μ, 0 < q x) :
    ∀ᵐ x ∂μ, 0 < conditionalMoment (ν := ν) p V q x := by
  filter_upwards [hm,hq,hVp.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    Measure.ae_ae_of_ae_prod hV] with x hx hqx hVpi hp0x hVx
  have hpm : 0 < ∫ y, p (x,y) ∂ν := by
    change (∫ y, p (x,y) ∂ν)=q x at hx
    rw [hx]; exact hqx
  exact div_pos (weighted_integral_positive _ _ hp0x hVx hVpi hpm) hqx
end
end Calibration

/-- Compatibility of the generic product-space flux with the previously
verified plane definition. -/
theorem product_flux_eq_actual (p V : (ℝ × ℝ) → ℝ) (q : ℝ → ℝ) :
    Calibration.flux (ν := volume) p V q = actualCalibratedFlux p V q := rfl
end LSV
