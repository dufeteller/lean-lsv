import LSV.PlanarGaussianTransition
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def planarGaussianHistoryKernel (d : ℕ → PlanarGaussianStep) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → ℝ × ℝ) (ℝ × ℝ) :=
  (d n).kernel.comap (fun z=>z ⟨n,Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)

instance planarGaussianHistoryKernel_markov (d : ℕ → PlanarGaussianStep) (n : ℕ) :
    IsMarkovKernel (planarGaussianHistoryKernel d n) := by
  unfold planarGaussianHistoryKernel
  infer_instance

/-- A concrete discrete trajectory law for the planar Gaussian scheme.
Its initial probability need not have a first or second moment. -/
def planarGaussianTrajectoryLaw (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : ProbabilityMeasure (ℕ → ℝ × ℝ) :=
  ⟨Kernel.trajMeasure (μ₀ : Measure (ℝ × ℝ)) (planarGaussianHistoryKernel d),
    inferInstance⟩

def planarGaussianMarginal (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) : ProbabilityMeasure (ℝ × ℝ) :=
  (planarGaussianTrajectoryLaw d μ₀).map (fun z=>z n)

theorem planarGaussianMarginal_zero (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) : planarGaussianMarginal d μ₀ 0=μ₀ := by
  apply Subtype.ext
  change ((Kernel.traj (X:=fun _=>ℝ × ℝ) (planarGaussianHistoryKernel d) 0) ∘ₘ
    (μ₀ : Measure (ℝ × ℝ)).map
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0=>ℝ × ℝ)).symm).map
        (fun z : ℕ → ℝ × ℝ=>z 0)=(μ₀ : Measure (ℝ × ℝ))
  rw [Measure.map_comp _ _ (by fun_prop)]
  have hk : (Kernel.traj (X:=fun _=>ℝ × ℝ) (planarGaussianHistoryKernel d) 0).map
      (fun z=>z 0)=
      Kernel.deterministic (fun z : (i : Finset.Iic 0) → ℝ × ℝ=>z ⟨0,by simp⟩)
        (by fun_prop) := by
    change (Kernel.traj (X:=fun _=>ℝ × ℝ) (planarGaussianHistoryKernel d) 0).map
      ((fun z : (i : Finset.Iic 0) → ℝ × ℝ=>z ⟨0,by simp⟩) ∘ frestrictLe 0)=_
    rw [Kernel.map_comp_right _ (measurable_frestrictLe 0) (by fun_prop),
      Kernel.traj_map_frestrictLe_of_le (le_refl 0)]
    rw [Kernel.deterministic_map]
    rfl
    fun_prop
  rw [hk,Measure.deterministic_comp_eq_map,Measure.map_map (by fun_prop) (by fun_prop)]
  change (μ₀ : Measure (ℝ × ℝ)).map (fun x=>x)=(μ₀ : Measure (ℝ × ℝ))
  exact Measure.map_id'

/-- The Markov property is derived from the constructed trajectory law. -/
theorem planarGaussianTrajectoryLaw_condDistrib (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    condDistrib (fun z : ℕ → ℝ × ℝ=>z (n+1)) (frestrictLe n)
        (planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ))
      =ᵐ[((planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ)).map
        (frestrictLe n))] planarGaussianHistoryKernel d n :=
  Kernel.condDistrib_trajMeasure

theorem planarGaussianMarginal_succ (d : ℕ → PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ × ℝ)) (n : ℕ) :
    (planarGaussianMarginal d μ₀ (n+1) : Measure (ℝ × ℝ))=
      (d n).kernel ∘ₘ (planarGaussianMarginal d μ₀ n : Measure (ℝ × ℝ)) := by
  let P := (planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ → ℝ × ℝ))
  have he := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _=>ℝ × ℝ) (μ₀:=(μ₀ : Measure (ℝ × ℝ)))
    (κ:=planarGaussianHistoryKernel d) (a:=n)
  have hh := congrArg
    (fun ν : Measure (((i : Finset.Iic n) → ℝ × ℝ) × (ℝ × ℝ))=>ν.snd) he
  rw [Measure.snd_compProd,Measure.snd,Measure.map_map measurable_snd (by fun_prop)] at hh
  change (planarGaussianHistoryKernel d n ∘ₘ P.map (frestrictLe n))=
    P.map (fun z=>z (n+1)) at hh
  change P.map (fun z=>z (n+1))=_
  rw [← hh]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  change _=∫⁻ a,((d n).kernel a) s ∂(P.map (fun z=>z n))
  rw [lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop),
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  rfl

end
end LSV
