import LSV.Classical.CenteredFactorWeakTests
import LSV.Classical.ActualWeakFactorRoot
import LSV.Classical.ActualTemporalEntropyDissipation

open MeasureTheory Set Filter
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Perspective energies commute exactly with centring and zero extension. -/
theorem centeredSpaceTimeField_perspective (Lx Ly : ℝ)
    (D c : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    (centeredSpaceTimeField Lx Ly D w)^2/centeredSpaceTimeField Lx Ly c w=
      centeredSpaceTimeField Lx Ly (fun u=>(D u)^2/c u) w := by
  dsimp only [centeredSpaceTimeField]
  by_cases hz : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hz]
  · simp only [indicator_of_notMem hz,zero_pow (by norm_num : (2:ℕ)≠0),zero_div]

namespace ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
variable {g : ClassicalPeriodicScalarCurve} {S : ClassicalSelectedFiniteDensitySequence g}
  {L : S.StrongDensityLimit} (r : S.DissipationRepresentative L)

/-- Actual centred factor derivative, used only against interior tests. -/
def centeredDy : ℝ×(ℝ×ℝ)→ℝ :=
  centeredSpaceTimeField g.initial.Lx g.initial.Ly r.Dy

/-- The perspective weight is the density divided by eta squared, not a
coefficient supremum. This is the weight that has a strong whole-space limit. -/
def centeredFactorInverseDensity (_ : S.DissipationRepresentative L) : ℝ×(ℝ×ℝ)→ℝ :=
  centeredSpaceTimeField g.initial.Lx g.initial.Ly
    (fun w=>L.density w/(g.timeEta (w.1,w.2.2))^2)

theorem centeredFactorInverseDensity_zero (w : ℝ×(ℝ×ℝ))
    (hz : r.centeredFactorInverseDensity w=0) : r.centeredDy w=0 := by
  dsimp only [centeredFactorInverseDensity,centeredDy,centeredSpaceTimeField] at *
  by_cases hc : w.2+(g.initial.Lx/2,g.initial.Ly/2)∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly
  · rw [indicator_of_mem hc] at hz ⊢
    have hp := (div_eq_zero_iff.mp hz).resolve_right
      (pow_ne_zero 2 ((g.coeff w.1).peta _).ne')
    exact r.zy _ hp
  · simp only [indicator_of_notMem hc]

theorem centered_factor_energy (hg : g.SmoothFactorTimeProfile)
    (δ : ℝ) (hδ : 0<δ) (hδT : δ<g.T) :
    let μ := (volume.restrict (Icc δ g.T)).prod (volume : Measure (ℝ×ℝ))
    Integrable r.centeredDy μ ∧ Integrable r.centeredFactorInverseDensity μ ∧
    (∀ᵐ w ∂μ,0≤r.centeredFactorInverseDensity w) ∧
    Integrable (fun w=>(r.centeredDy w)^2/r.centeredFactorInverseDensity w) μ ∧
    (∫ w,(r.centeredDy w)^2/r.centeredFactorInverseDensity w ∂μ)≤
      ∫ t in δ..g.T,r.timeEnergy t := by
  intro μ
  let κ := volume.restrict (Icc δ g.T)
  let ν := rectangleMeasure g.initial.Lx g.initial.Ly
  have hsub : Icc δ g.T⊆Ioc 0 g.T:=fun t ht=>⟨hδ.trans_le ht.1,ht.2⟩
  have hκ : κ≤activeTimeMeasure g.T:=Measure.restrict_mono hsub le_rfl
  have hle : κ.prod ν≤activeRectMeasure g.T g.initial.Lx g.initial.Ly:=
    Measure.prod_mono hκ le_rfl
  have hci : Integrable (fun w=>L.density w/(g.timeEta (w.1,w.2.2))^2) (κ.prod ν) := by
    have hh:=(S.actual_factor_inverse_density_L1 hg L).1.mono_measure hle
    change Integrable (fun w=>((g.timeEta (w.1,w.2.2))^2)⁻¹*L.density w) _ at hh
    simpa only [div_eq_mul_inv,mul_comm] using hh
  have hc0 : ∀ᵐ w ∂κ.prod ν,0≤L.density w/(g.timeEta (w.1,w.2.2))^2 := by
    filter_upwards [(S.actual_density_active_rect_L1 L).2.1.filter_mono (ae_mono hle)] with w hw
    exact div_nonneg hw (sq_nonneg _)
  have hiE := r.iy.mono_measure hle
  have he (w : ℝ×(ℝ×ℝ)) :
      (r.centeredDy w)^2/r.centeredFactorInverseDensity w=
      centeredSpaceTimeField g.initial.Lx g.initial.Ly
        (fun u=>(g.timeEta (u.1,u.2.2))^2*(r.Dy u)^2/L.density u) w := by
    rw [centeredDy,centeredFactorInverseDensity,centeredSpaceTimeField_perspective]
    congr 1
    ext u
    rw [div_div_eq_mul_div]
    ring
  obtain ⟨heI,heEq⟩ := centeredSpaceTimeField_integrable_and_integral κ
    g.initial.Lx g.initial.Ly _ hiE
  have heI' : Integrable (fun w=>(r.centeredDy w)^2/r.centeredFactorInverseDensity w) μ := by
    simpa only [he] using heI
  refine ⟨(centeredSpaceTimeField_integrable_and_integral κ _ _ _ (r.wy.2.1.mono_measure hle)).1,
    (centeredSpaceTimeField_integrable_and_integral κ _ _ _ hci).1,
    centeredSpaceTimeField_nonnegative κ _ _ _ hc0,heI',?_⟩
  simp_rw [he]
  rw [heEq,integral_prod _ hiE]
  have hEi := r.energy_integrable.mono_measure hle
  have hfactor := (r.actual_weak_factor_energy_le_total hg).filter_mono (ae_mono hκ)
  have hh := integral_mono_ae hiE.integral_prod_left hEi.integral_prod_left
    (hfactor.mono (fun _ ht=>ht.2.2))
  have hcc : volume.restrict (Icc δ g.T)=volume.restrict (Ioc δ g.T):=
    Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=(volume:Measure ℝ))).symm
  simpa only [κ,hcc,intervalIntegral.integral_of_le hδT.le,
    ClassicalSelectedFiniteDensitySequence.DissipationRepresentative.weakFactorEnergy,
    ClassicalSelectedFiniteDensitySequence.DissipationRepresentative.timeEnergy] using hh

end ClassicalSelectedFiniteDensitySequence.DissipationRepresentative
end
end LSV
