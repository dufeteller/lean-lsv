import LSV.PlanarKilledOccupation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Surviving occupation is supported strictly inside the spatial exit
ball. The exit endpoint carries no surviving occupation. -/
theorem planarKilledOccupation_spatial_lt (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T) :
    ∀ᵐw∂planarKilledOccupation T hT P R t, ‖w.2‖<R := by
  unfold planarKilledOccupation
  apply (ae_map_iff (show Measurable
    (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) => (w.1,w.2 (scalarTimeClamp T hT w.1))) by
      fun_prop).aemeasurable (measurableSet_lt measurable_snd.norm measurable_const)).mpr
  filter_upwards [ae_restrict_mem (planarPathAlive_clamp_measurableSet T hT R)] with w hw
  exact (planarPathAlive_iff hT R _ w.2).mp hw _ le_rfl

end
end LSV
