import LSV.ScalarDrivenEulerConvergence
import LSV.ScalarEulerInputPath
import LSV.ContinuousPathReconstruction
import LSV.MeanSquareMeasurableFactor

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The value of the weak solution at t is a Borel function of its initial
state and the Brownian path stopped at t. This is obtained from the actual
Euler recurrence, not assumed as a strong-solution hypothesis. -/
theorem scalarEuler_coordinate_factor (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (B : C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ))
    (hB : ∀ᵐ z ∂(P:Measure _),∀ s,B z s=W s z)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _) ∧
      d.scalarCoupledEulerEnergy hT.le P W n t≤e n)
    (t : Icc (0:ℝ) d.T) :
    ∃ f : ℝ × C(Icc (0:ℝ) d.T,ℝ) → ℝ,Measurable f ∧
      (fun z => z t)=ᵐ[(P:Measure _)]
        (fun z => f (z ⟨0,⟨le_rfl,hT.le⟩⟩,scalarStoppedPath t (B z))) := by
  let ξ := fun z : C(Icc (0:ℝ) d.T,ℝ) => z ⟨0,⟨le_rfl,hT.le⟩⟩
  let I := fun z => (ξ z,scalarStoppedPath t (B z))
  let F := fun n p => d.scalarDrivenEulerPath hT.le n p t
  have hF (n) : Measurable (F n) :=
    (ContinuousMap.measurable_eval t).comp (d.scalarDrivenEulerPath_measurable hT.le n)
  have hEq (n) : (fun z => F n (I z))=ᵐ[(P:Measure _)]
      (d.scalarCoupledEuler hT.le W n t) := by
    filter_upwards [hB] with z hz
    change d.scalarDrivenEulerPath hT.le n (ξ z,scalarStoppedPath t (B z)) t=_
    rw [d.scalarDrivenEulerPath_stop hT n t (ξ z,B z)]
    exact d.scalarDrivenEulerPath_apply_input hT.le n ξ W B z hz t
  have hm (n) : MemLp (fun z => F n (I z)-z t) 2 (P:Measure _) :=
    (memLp_congr_ae (by filter_upwards [hEq n] with z hz; rw [hz])).mpr (hb n t).1
  have hE (n) : (∫ z,(F n (I z)-z t)^2 ∂(P:Measure _))≤e n := by
    have hi : (∫ z,(F n (I z)-z t)^2 ∂(P:Measure _))=
        d.scalarCoupledEulerEnergy hT.le P W n t :=
      integral_congr_ae (by filter_upwards [hEq n] with z hz; rw [hz])
    rw [hi]
    exact (hb n t).2
  exact exists_measurable_factor_of_square_error (P:Measure _) I F hF (fun z => z t) hm e he hE

/-- The same weak solution has a measurable continuous-path map from
(initial state, Brownian path), together with measurable past-only versions
at every time. Transport to an arbitrary Brownian space is a separate step. -/
theorem scalarEuler_measurable_solution_map (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (W : Icc (0:ℝ) d.T → C(Icc (0:ℝ) d.T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian d.T hT.le (P:Measure _) (scalarNaturalPathFiltration d.T) W)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n t,MemLp (fun z => d.scalarCoupledEuler hT.le W n t z-z t) 2 (P:Measure _) ∧
      d.scalarCoupledEulerEnergy hT.le P W n t≤e n) :
    ∃ B : C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable B ∧
      (∀ᵐ z ∂(P:Measure _),∀ t,B z t=W t z) ∧
      ∃ F : ℝ × C(Icc (0:ℝ) d.T,ℝ) → C(Icc (0:ℝ) d.T,ℝ),Measurable F ∧
        (∀ᵐ z ∂(P:Measure _),F (z ⟨0,⟨le_rfl,hT.le⟩⟩,B z)=z) ∧
        ∀ t,∃ f : ℝ × C(Icc (0:ℝ) d.T,ℝ) → ℝ,Measurable f ∧
          (∀ᵐ z ∂(P:Measure _),
            F (z ⟨0,⟨le_rfl,hT.le⟩⟩,B z) t=
              f (z ⟨0,⟨le_rfl,hT.le⟩⟩,scalarStoppedPath t (B z))) := by
  obtain ⟨B,hBm,hBe⟩ := exists_measurable_continuous_path_version (P:Measure _) d.T W
    (fun t => ((hW.stronglyAdapted t).mono ((scalarNaturalPathFiltration d.T).le t)).measurable)
    hW.continuous_ae
  have ht := d.scalarEuler_coordinate_factor hT P W B hBe e he hb
  let I := fun z : C(Icc (0:ℝ) d.T,ℝ) => (z ⟨0,⟨le_rfl,hT.le⟩⟩,B z)
  have hf (t) : ∃ f : ℝ × C(Icc (0:ℝ) d.T,ℝ) → ℝ,Measurable f ∧
      (fun z => z t)=ᵐ[(P:Measure _)](fun z => f (I z)) := by
    obtain ⟨f,hfm,hfe⟩ := ht t
    exact ⟨fun p => f (p.1,scalarStoppedPath t p.2),
      hfm.comp (measurable_fst.prodMk ((scalarStoppedPath_continuous t).measurable.comp measurable_snd)),hfe⟩
  obtain ⟨F,hFm,hFe⟩ := exists_measurable_continuous_path_factor (P:Measure _) d.T I id hf
  refine ⟨B,hBm,hBe,F,hFm,hFe.symm,?_⟩
  intro t
  obtain ⟨f,hfm,hfe⟩ := ht t
  refine ⟨f,hfm,?_⟩
  filter_upwards [hFe,hfe] with z hz hzt
  change z=F (I z) at hz
  rw [← hz]
  exact hzt

end OriginalLSVCoefficientValues
end
end LSV
