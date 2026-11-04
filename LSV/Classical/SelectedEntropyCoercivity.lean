import LSV.SelectedEntropyCoercivity
import LSV.TorusEntropyCoercivity
import LSV.Classical.ActualEntropyBV

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Auxiliary fixed-torus budget, derived from primitive coefficient
continuity and actual probability mass. Its constant is NOT asserted
uniform on growing tori; the preceding moment-based coercivity can instead
use the original scalar-law moment budget when that bridge is proved. -/
theorem actual_finite_inverse_factor_budget (hg : g.SmoothFactorTimeProfile) :
    ∃ Q : ℝ, 0<Q ∧ ∀ n (i : Fin (n+1)), ((S.trajectory n).D i.succ).inverseFactorMoment≤Q := by
  obtain ⟨C,hC,hb⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly
    g.timeFactorInverseWeight (g.timeFactorInverseWeight_continuous hg)
  refine ⟨C+1,by linarith,?_⟩
  intro n i
  let d := (S.trajectory n).D i.succ
  have hprof := (S.trajectory n).profile i.succ
  have hm : rectIntegral d.Lx d.Ly (fun x y => d.p (x,y))=1 := by
    rw [hprof.1,hprof.2.1]; exact (S.trajectory n).mass i.succ
  have hη : Continuous (fun z : ℝ × ℝ => d.eta z.2) := d.seta.continuous.comp continuous_snd
  have hL : Continuous (fun z => d.p z/(d.eta z.2)^2) := d.sp.continuous.div (hη.pow 2)
    (fun z => pow_ne_zero _ (ne_of_gt (d.peta z.2)))
  have hR : Continuous (fun z => (C+1)*d.p z) := continuous_const.mul d.sp.continuous
  have hbound := rectIntegral_mono_on d.Lx d.Ly _ _ hL hR (fun z hz => by
    have hz' : z∈Icc 0 g.initial.Lx ×ˢ Icc 0 g.initial.Ly := by
      change z∈Icc 0 d.Lx ×ˢ Icc 0 d.Ly at hz
      rw [hprof.1,hprof.2.1] at hz
      exact hz
    have hc := hb (g.time (n+1) i.succ,z) ⟨g.time_mem _ (Nat.succ_pos n) _,hz'⟩
    have hηeq : d.eta=(g.coeff (g.time (n+1) i.succ)).eta := by
      dsimp only [d]; rw [(S.trajectory n).candidate_eq i]; rfl
    have hinv : (d.eta z.2)^(-2:ℤ)≤C+1 := by
      rw [hηeq]
      change ((g.coeff (g.time (n+1) i.succ)).eta z.2)^(-2:ℤ)≤C+1
      have hh : ((d.eta z.2)^2)⁻¹≤C := by
        rw [hηeq]
        exact (le_abs_self _).trans hc
      rw [← hηeq]
      simpa only [zpow_neg,zpow_ofNat] using hh.trans (show C≤C+1 by linarith)
    change d.p z/(d.eta z.2)^2≤(C+1)*d.p z
    have hi : ((d.eta z.2)^2)⁻¹≤C+1 := by simpa only [zpow_neg,zpow_ofNat] using hinv
    simpa only [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left hi (d.pp z).le)
  have he : rectIntegral d.Lx d.Ly (fun x y => (C+1)*d.p (x,y))=(C+1)*
      rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := by
    unfold rectIntegral; simp_rw [integral_const_mul]
  rw [he,hm,mul_one] at hbound
  exact hbound

/-- The nonlinear entropy coercivity is instantiated on the ACTUAL solved
cells, uniformly in all selected discretization parameters for fixed g.
There is no assumed entropy/Fisher estimate for a joint solution. -/
theorem actual_selected_entropy_threshold_coercivity (hg : g.SmoothFactorTimeProfile)
    (hL : 1≤g.initial.Ly) :
    ∃ Q : ℝ, 0<Q ∧ ∀ n, ∀ᵐ t ∂activeTimeMeasure g.T,
      Real.log 2≤S.entropy n t →
        Real.exp (2*S.entropy n t)≤4*Q*S.entropyDissipation n t := by
  obtain ⟨Q,hQ,hb⟩ := S.actual_finite_inverse_factor_budget hg
  refine ⟨Q,hQ,fun n => ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hc : t∈Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ hc
  let d := (S.trajectory n).D i.succ
  have hprof := (S.trajectory n).profile i.succ
  have hm : (∫ x in Icc 0 d.Lx, d.q x)=1 := by
    rw [hprof.1,hprof.2.2]
    exact g.mass_q _ (g.time_mem _ (Nat.succ_pos n) _)
  have he : S.entropy n t=d.conditionalEntropy :=
    finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t hi
  have hD : S.entropyDissipation n t=d.dissipation :=
    finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i t hi
  rw [he,hD]
  exact d.entropy_threshold_coercivity Q hm (by rw [hprof.2.1]; exact hL) (hb n i)
end ClassicalSelectedFiniteDensitySequence
end
end LSV
