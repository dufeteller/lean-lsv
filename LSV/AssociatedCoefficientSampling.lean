import LSV.ActualMixedCoreLimit

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology
set_option autoImplicit false
namespace LSV
noncomputable section

theorem active_joint_ae_cylinder (T Lx Ly : ℝ) :
    ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure T Lx Ly,
      w.1.1 ∈ Ioc 0 T ∧ (w.1.2,w.2) ∈ Icc 0 Lx ×ˢ Icc 0 Ly := by
  have ht : ∀ᵐ w : (ℝ × ℝ) × ℝ ∂activeJointMeasure T Lx Ly, w.1.1 ∈ Ioc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc))
  have hz : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂((volume : Measure ℝ).prod (rectangleMeasure Lx Ly)),
      w.2 ∈ Icc 0 Lx ×ˢ Icc 0 Ly := Measure.quasiMeasurePreserving_snd.ae (rectangleMeasure_ae_mem Lx Ly)
  exact ht.and (active_cylinder_ae T Lx Ly _ hz)

namespace SmoothPeriodicScalarCurve

def sampledField (g : SmoothPeriodicScalarCurve) (N : ℕ) (F : ℝ × (ℝ × ℝ) → ℝ)
    (w : ℝ × (ℝ × ℝ)) : ℝ :=
  finiteCellStep (g.tau N) (fun i : Fin N => F (g.time N i.succ,w.2)) w.1

def associatedSampledField (g : SmoothPeriodicScalarCurve) (n : ℕ) (F : ℝ × (ℝ × ℝ) → ℝ)
    (w : (ℝ × ℝ) × ℝ) : ℝ := g.sampledField (n+1) F (w.1.1,(w.1.2,w.2))

theorem sampledField_measurable (g : SmoothPeriodicScalarCurve) (N : ℕ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) : Measurable (g.sampledField N F) :=
  finiteCellStep_parameter_measurable (g.tau N) _ (fun i =>
    (hF.comp (continuous_const.prodMk continuous_id)).measurable)

theorem associatedSampledField_measurable (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) : Measurable (g.associatedSampledField n F) :=
  (g.sampledField_measurable (n+1) F hF).comp
    ((measurable_fst.fst).prodMk ((measurable_fst.snd).prodMk measurable_snd))

/-- A common bound and almost-everywhere coefficient convergence are derived
from continuity on the actual cylinder and the true grid endpoints. -/
theorem associatedSampledField_bounds_tendsto (g : SmoothPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly, |g.associatedSampledField n F w| ≤ C) ∧
      (∀ᵐ w ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly,
        Tendsto (fun n => g.associatedSampledField n F w) atTop (𝓝 (F (w.1.1,(w.1.2,w.2))))) := by
  obtain ⟨C,hC,hbound⟩ := continuous_cylinder_bound g.T g.initial.Lx g.initial.Ly F hF
  refine ⟨C,hC,?_,?_⟩
  · intro n
    filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    have ht : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]
      exact hw.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht
    unfold associatedSampledField sampledField
    rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi]
    exact hbound _ ⟨g.time_mem (n+1) (Nat.succ_pos n) i.succ,hw.2⟩
  · filter_upwards [active_joint_ae_cylinder g.T g.initial.Lx g.initial.Ly] with w hw
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := g.continuous_coefficient_cell_modulus F hF (ε/2) (half_pos hε)
    have hmesh : ∀ᶠ n : ℕ in atTop, g.tau (n+1) ≤ δ :=
      (SelectedFiniteDensitySequence.time_mesh_tendsto (g := g)).eventually (eventually_le_nhds hδ)
    filter_upwards [hmesh] with n hn
    have ht : w.1.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rw [g.total_grid_time (n+1) (Nat.succ_pos n)]
      exact hw.1
    obtain ⟨i,hi⟩ := gridTimeCell_cover (g.tau (n+1)) w.1.1 ht
    have hm := hmod (n+1) (Nat.succ_pos n) hn i w.1.1 hi (w.1.2,w.2) hw.2
    have he : ((i.val:ℝ)+1)*g.tau (n+1)=g.time (n+1) i.succ := by
      simp only [time,Fin.val_succ,Nat.cast_add,Nat.cast_one]
    rw [he] at hm
    unfold associatedSampledField sampledField
    rw [finiteCellStep_on_cell _ (g.tau_positive (n+1) (Nat.succ_pos n)) _ i w.1.1 hi,Real.dist_eq]
    exact hm.trans_lt (by linarith)

/-- Strong convergence is preserved under the actual sampled continuous
multipliers, on the same sequence and without supplying their convergence. -/
theorem sampled_multiplier_L1_tendsto (g : SmoothPeriodicScalarCurve)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop)
    (un : ℕ → (ℝ × ℝ) × ℝ → ℝ) (u : (ℝ × ℝ) × ℝ → ℝ)
    (hun : ∀ n, Integrable (un n) (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hu : Integrable u (activeJointMeasure g.T g.initial.Lx g.initial.Ly))
    (hL1 : Tendsto (fun n => ∫ w, |un n w-u w| ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0)) :
    Integrable (fun w => F (w.1.1,(w.1.2,w.2))*u w) (activeJointMeasure g.T g.initial.Lx g.initial.Ly) ∧
    Tendsto (fun n => ∫ w, |g.associatedSampledField (f n) F w*un n w-F (w.1.1,(w.1.2,w.2))*u w|
      ∂activeJointMeasure g.T g.initial.Lx g.initial.Ly) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound,ht⟩ := g.associatedSampledField_bounds_tendsto F hF
  exact bounded_multiplier_L1 un (fun n => g.associatedSampledField (f n) F) u
    (fun w => F (w.1.1,(w.1.2,w.2))) C hun hu
    (fun n => (g.associatedSampledField_measurable (f n) F hF).aestronglyMeasurable)
    (hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))).aestronglyMeasurable
    hC (fun n => hbound (f n)) (ht.mono (fun w hw => hw.comp hf)) hL1
end SmoothPeriodicScalarCurve
end
end LSV
