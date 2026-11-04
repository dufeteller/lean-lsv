import LSV.ActualEntropyHxTimeLimit
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualEntropyHxDensityLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def finiteEntropyHxDensity (n : ℕ) (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) =>
    let d := (S.trajectory n).D i.succ
    d.aw w.2*d.p w.2*(d.ellX w.2-d.n w.2.1)^2) w.1

def entropyHxSource (n : ℕ) : ℝ → ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) => ((S.trajectory n).D i.succ).sourceHx)

def limitEntropyHxSource (L : S.StrongDensityLimit) (t : ℝ) : ℝ :=
  ∫ z, S.limitEntropyHxDensity L ((t,z.1),z.2) ∂rectangleMeasure g.initial.Lx g.initial.Ly

theorem finiteEntropyHxDensity_actual_field (n : ℕ) (w : (ℝ × ℝ) × ℝ)
    (ht : w.1.1 ∈ Ioc 0 g.T) :
    S.finiteEntropyHxDensity n (w.1.1,(w.1.2,w.2))=S.entropyHxDensity n w := by
  have ht' : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
    rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
  obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ ht'
  have hflux := S.associated_flux_equals_finite_flux n w ht
  have ha : ((S.trajectory n).D i.succ).a=(g.averagedCoeff (n+1) (Nat.succ_pos n) i).a := by
    rw [(S.trajectory n).candidate_eq i]; rfl
  have he : ((S.trajectory n).D i.succ).ellX (w.1.2,w.2)=
      g.timeLogX (g.time (n+1) i.succ,(w.1.2,w.2)) := by
    rw [(S.trajectory n).candidate_eq i]; rfl
  unfold entropyHxDensity
  rw [hflux]
  change finiteCellStep (g.tau (n+1)) _ w.1.1 =
    finiteCellStep (g.tau (n+1)) _ w.1.1 *
      (finiteCellStep (g.tau (n+1)) _ w.1.1-finiteCellStep (g.tau (n+1)) _ w.1.1)^2 *
      finiteCellStep (g.tau (n+1)) _ w.1.1
  simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
  unfold TorusLSVData.aw
  rw [ha,he]
  ring

theorem finiteEntropyHxDensity_integrable (n : ℕ) :
    Integrable (S.finiteEntropyHxDensity n)
      (volume.prod (rectangleMeasure g.initial.Lx g.initial.Ly)) := by
  unfold finiteEntropyHxDensity
  apply finiteCell_spatial_field_integrable (g.tau (n+1)) g.initial.Lx g.initial.Ly
    (fun i : Fin (n+1) => fun z =>
      ((S.trajectory n).D i.succ).aw z*((S.trajectory n).D i.succ).p z*
        (((S.trajectory n).D i.succ).ellX z-((S.trajectory n).D i.succ).n z.1)^2)
  intro i
  let d := (S.trajectory n).D i.succ
  exact (d.smooth_aw.continuous.mul d.sp.continuous).mul
    ((d.smooth_ellX.continuous.sub (d.smooth_n.continuous.comp continuous_fst)).pow 2)

theorem finiteEntropyHxDensity_spatial_integral (n : ℕ) (t : ℝ) :
    (∫ z, S.finiteEntropyHxDensity n (t,z) ∂rectangleMeasure g.initial.Lx g.initial.Ly)=
      S.entropyHxSource n t := by
  have hc (i : Fin (n+1)) : Continuous (fun z =>
      let d := (S.trajectory n).D i.succ
      d.aw z*d.p z*(d.ellX z-d.n z.1)^2) := by
    let d := (S.trajectory n).D i.succ
    exact (d.smooth_aw.continuous.mul d.sp.continuous).mul
      ((d.smooth_ellX.continuous.sub (d.smooth_n.continuous.comp continuous_fst)).pow 2)
  unfold finiteEntropyHxDensity
  rw [finiteCell_spatial_integral _ _ _ _ _ hc]
  have he (i : Fin (n+1)) : (∫ z,
      ((S.trajectory n).D i.succ).aw z*((S.trajectory n).D i.succ).p z*
        (((S.trajectory n).D i.succ).ellX z-((S.trajectory n).D i.succ).n z.1)^2
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)=((S.trajectory n).D i.succ).sourceHx := by
    let d := (S.trajectory n).D i.succ
    have h := rectIntegral_eq_product_integral g.initial.Lx g.initial.Ly _ (hc i)
    change _=∫ z, _ ∂rectangleMeasure g.initial.Lx g.initial.Ly at h
    rw [← h]
    change rectIntegral g.initial.Lx g.initial.Ly _=rectIntegral d.Lx d.Ly _
    rw [(S.trajectory n).profile i.succ |>.1,(S.trajectory n).profile i.succ |>.2.1]
    rfl
  simp_rw [he]
  rfl

/-- The actual scalar Hx_i in the discrete entropy inequality converges in
L1(time), to the quadratic source built from the SAME limiting density. -/
theorem actual_entropyHx_source_time_L1 (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit) :
    Integrable (S.limitEntropyHxSource L) (activeTimeMeasure g.T) ∧
      Tendsto (fun j => ∫ t,
        |S.entropyHxSource (L.index j) t-S.limitEntropyHxSource L t| ∂activeTimeMeasure g.T)
        atTop (𝓝 0) := by
  let μt := activeTimeMeasure g.T
  let μz := rectangleMeasure g.initial.Lx g.initial.Ly
  let Fn := fun j => S.finiteEntropyHxDensity (L.index j)
  let F := fun w : ℝ × (ℝ × ℝ) => S.limitEntropyHxDensity L ((w.1,w.2.1),w.2.2)
  have hm := measurePreserving_prodAssoc μt (volume.restrict (Icc 0 g.initial.Lx))
    (volume.restrict (Icc 0 g.initial.Ly))
  have hh := S.actual_entropyHx_density_L1 hg L
  have hF : Integrable F (μt.prod μz) :=
    (hm.integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).mp hh.1
  have hFn (j : ℕ) : Integrable (Fn j) (μt.prod μz) :=
    (S.finiteEntropyHxDensity_integrable _).mono_measure
      (Measure.prod_mono Measure.restrict_le_self (le_refl _))
  have htime : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
      w.1.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have hconv : Tendsto (fun j => ∫ w, |Fn j w-F w| ∂μt.prod μz) atTop (𝓝 0) := by
    have he (j : ℕ) : (∫ w, |Fn j w-F w| ∂μt.prod μz)=
        ∫ w, |S.entropyHxDensity (L.index j) w-S.limitEntropyHxDensity L w|
          ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly := by
      change (∫ w, |Fn j w-F w| ∂(activeTimeMeasure g.T).prod
        ((volume.restrict (Icc 0 g.initial.Lx)).prod (volume.restrict (Icc 0 g.initial.Ly)))) = _
      rw [← hm.integral_comp' (fun w => |Fn j w-F w|)]
      apply integral_congr_ae
      filter_upwards [htime] with w hw
      change |S.finiteEntropyHxDensity (L.index j) (w.1.1,(w.1.2,w.2))-
        S.limitEntropyHxDensity L w|=_
      rw [S.finiteEntropyHxDensity_actual_field _ _ hw]
    simpa only [he] using hh.2
  have ht := marginal_L1_tendsto Fn F hFn hF hconv
  change Tendsto (fun j => ∫ t, |(∫ z, S.finiteEntropyHxDensity (L.index j) (t,z) ∂μz)-
    (∫ z, F (t,z) ∂μz)| ∂μt) atTop (𝓝 0) at ht
  dsimp only [μz] at ht
  simp_rw [S.finiteEntropyHxDensity_spatial_integral] at ht
  exact ⟨hF.integral_prod_left,ht⟩
end ClassicalSelectedFiniteDensitySequence

end
end LSV
