import LSV.PeriodicSourceBounds

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace TorusLSVData

/-- On a fixed torus the source bound depends only on the coefficients and
prescribed scalar marginal. No bound on the joint density is assumed. -/
theorem sources_uniform_same_coefficients (d0 : TorusLSVData) (ρstar : ℝ) (hρstar : ρstar < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ e : TorusLSVData,
      e.Lx=d0.Lx → e.Ly=d0.Ly → e.V=d0.V → e.rho=d0.rho → e.a=d0.a →
      e.eta=d0.eta → e.b=d0.b → e.q=d0.q →
      (2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) ≤ G := by
  obtain ⟨CV,hCV,hV⟩ := exists_rectangle_abs_bound d0.Lx d0.Ly d0.V d0.sV.continuous
  obtain ⟨CI,hCI,hVi⟩ := exists_rectangle_abs_bound d0.Lx d0.Ly (fun w => (d0.V w)⁻¹)
    (d0.sV.continuous.inv₀ (fun w => ne_of_gt (d0.pV w)))
  obtain ⟨CL,hCL,hL⟩ := exists_rectangle_abs_bound d0.Lx d0.Ly d0.ellX d0.smooth_ellX.continuous
  obtain ⟨CH,hCH,hH⟩ := exists_rectangle_abs_bound d0.Lx d0.Ly
    (fun w => (d0.k w)^2+(d0.driftRem w.2)^2)
    ((d0.smooth_k.continuous.pow 2).add ((d0.smooth_driftRem.continuous.comp continuous_snd).pow 2))
  have hJcont : Continuous (fun x => (d0.coeff x)^2/d0.a x) :=
    (d0.smooth_coeff.continuous.pow 2).div d0.sa.continuous (fun x => ne_of_gt (d0.pa x))
  obtain ⟨CJ0,hJ0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hJcont.continuousOn : ContinuousOn (fun x => (d0.coeff x)^2/d0.a x) (Icc 0 d0.Lx))
  let CJ := |CJ0|
  have hCJ : 0 ≤ CJ := abs_nonneg _
  have hJ : ∀ x ∈ Icc 0 d0.Lx, (d0.coeff x)^2/d0.a x ≤ CJ := by
    intro x hx
    exact (le_abs_self _).trans ((hJ0 x hx).trans (le_abs_self _))
  obtain ⟨CA0,hA0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (d0.sa.continuous.continuousOn : ContinuousOn d0.a (Icc 0 d0.Lx))
  let CA := |CA0|
  have hCA : 0 ≤ CA := abs_nonneg _
  have hA : ∀ x ∈ Icc 0 d0.Lx, d0.a x ≤ CA := by
    intro x hx
    exact (le_abs_self _).trans ((hA0 x hx).trans (le_abs_self _))
  let mass := ∫ x in Icc 0 d0.Lx, d0.q x
  let G0 := (2*(CH*mass)+((CJ*(CV*CI))*mass)/2+((CA*(4*CL^2))*mass)/2)/(1-ρstar)
  refine ⟨|G0|,abs_nonneg _,?_⟩
  intro e hLx hLy hEV hErho hEa hEeta hEb hEq
  have hk : e.k=d0.k := by funext w; simp only [k,hErho,hEeta,hEV]
  have hd : e.driftRem=d0.driftRem := by funext y; simp only [driftRem,hEb,hEeta]
  have hell : e.ellX=d0.ellX := by funext w; simp only [ellX,hEV]
  have hcoef : e.coeff=d0.coeff := by funext x; simp only [coeff,S,hEa,hEq]
  have hrect : ∀ w ∈ fundamentalRectangle e.Lx e.Ly, w ∈ fundamentalRectangle d0.Lx d0.Ly := by
    intro w hw
    simpa only [hLx,hLy] using hw
  have hmass : (∫ x in Icc 0 e.Lx, e.q x)=mass := by rw [hLx,hEq]
  have hHu := e.sourceH_upper_on CH (fun w hw => by
    rw [hk,hd]
    exact (le_abs_self _).trans (hH w (hrect w hw)))
  have hJu := e.sourceJ_upper_on CV CI CJ hCV hCJ
    (fun w hw => by rw [hEV]; exact (le_abs_self _).trans (hV w (hrect w hw)))
    (fun w hw => by rw [hEV]; exact (le_abs_self _).trans (hVi w (hrect w hw)))
    (fun x hx => by rw [hcoef,hEa]; exact hJ x (by simpa only [hLx] using hx))
  have hXu := e.sourceHx_upper_on CA CL hCA hCL
    (fun x hx => by rw [hEa]; exact hA x (by simpa only [hLx] using hx))
    (fun w hw => by rw [hell]; exact hL w (hrect w hw))
  rw [hmass] at hHu hJu hXu
  have hnum : 2*e.sourceH+e.sourceJ/2+e.sourceHx/2 ≤
      2*(CH*mass)+((CJ*(CV*CI))*mass)/2+((CA*(4*CL^2))*mass)/2 := by linarith
  exact (div_le_div_of_nonneg_right hnum (by linarith : 0 ≤ 1-ρstar)).trans (le_abs_self G0)
end TorusLSVData

namespace PeriodicLSVCoefficients

/-- A single source constant for ALL smooth periodic entropy potentials.
It is derived from compactness of primitive coefficients and the supplied
independent scalar marginal, not assumed in a finite-step existence theorem. -/
theorem exponential_sources_uniform (d : PeriodicLSVCoefficients) (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (ρstar : ℝ) (hρstar : ρstar < 1) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (z : ℝ × ℝ → ℝ) (hz : ContDiff ℝ ∞ z)
      (hzper : PeriodicXY z d.Lx d.Ly),
      let e := d.densityData q z hq hpq hpqper hz hzper;
      (2*e.sourceH+e.sourceJ/2+e.sourceHx/2)/(1-ρstar) ≤ G := by
  have hp0 : PeriodicXY (fun _ : ℝ × ℝ => (0 : ℝ)) d.Lx d.Ly := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  let d0 := d.densityData q (fun _ => 0) hq hpq hpqper contDiff_const hp0
  obtain ⟨G,hG,hbound⟩ := d0.sources_uniform_same_coefficients ρstar hρstar
  refine ⟨G,hG,?_⟩
  intro z hz hzper
  let e := d.densityData q z hq hpq hpqper hz hzper
  apply hbound e rfl rfl rfl rfl rfl rfl rfl
  rw [d.densityData_marginal q z hq hpq hpqper hz hzper,
    d.densityData_marginal q (fun _ => 0) hq hpq hpqper contDiff_const hp0]
end PeriodicLSVCoefficients
end
end LSV
