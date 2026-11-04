import LSV.ScalarAveragedEulerCoefficient
import LSV.ScalarGaussianTransition
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The Euler transition uses the integral of the original variance over
the time cell. All its parameters are concrete functions of the original data. -/
def scalarEulerKernel (d : OriginalLSVCoefficientValues) (t h : ℝ) : Kernel ℝ ℝ :=
  scalarGaussianKernel (fun x=>x-h*d.scalarEulerVariance t h x/2)
    (fun x=>Real.toNNReal (h*d.scalarEulerVariance t h x))
    (by have hm := d.scalarEulerVariance_measurable t h; fun_prop)
    (by have hm := d.scalarEulerVariance_measurable t h; fun_prop)

instance scalarEulerKernel_markov (d : OriginalLSVCoefficientValues) (t h : ℝ) :
    IsMarkovKernel (d.scalarEulerKernel t h) := by
  unfold scalarEulerKernel
  infer_instance

theorem scalarEulerKernel_apply (d : OriginalLSVCoefficientValues) (t h x : ℝ) :
    d.scalarEulerKernel t h x=
      gaussianReal (x-h*d.scalarEulerVariance t h x/2)
        (Real.toNNReal (h*d.scalarEulerVariance t h x)) := rfl

theorem scalarEulerKernel_variance_bounds (d : OriginalLSVCoefficientValues)
    (t h : ℝ) (hh : 0<h) (x : ℝ) :
    h*d.amin≤(Real.toNNReal (h*d.scalarEulerVariance t h x):ℝ) ∧
    (Real.toNNReal (h*d.scalarEulerVariance t h x):ℝ)≤h*d.amax := by
  have hb := d.scalarEulerVariance_bounds t h hh x
  rw [Real.coe_toNNReal _ (mul_nonneg hh.le (d.amin_pos.le.trans hb.1))]
  exact ⟨mul_le_mul_of_nonneg_left hb.1 hh.le,mul_le_mul_of_nonneg_left hb.2 hh.le⟩

/-- This discrete stochastic law exists without an initial moment assumption. -/
def scalarEulerHistoryKernel (d : OriginalLSVCoefficientValues) (h : ℝ) (n : ℕ) :
    Kernel ((i : Finset.Iic n) → ℝ) ℝ :=
  (d.scalarEulerKernel ((n:ℝ)*h) h).comap
    (fun z=>z ⟨n,Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)

instance scalarEulerHistoryKernel_markov (d : OriginalLSVCoefficientValues) (h : ℝ) (n : ℕ) :
    IsMarkovKernel (d.scalarEulerHistoryKernel h n) := by
  unfold scalarEulerHistoryKernel
  infer_instance

def scalarEulerTrajectoryLaw (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Kernel.trajMeasure (μ₀ : Measure ℝ) (d.scalarEulerHistoryKernel h),inferInstance⟩

def scalarEulerLaw (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  (d.scalarEulerTrajectoryLaw h μ₀).map (fun z=>z n)

theorem scalarEulerLaw_zero (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) : d.scalarEulerLaw h μ₀ 0=μ₀ := by
  apply Subtype.ext
  change ((Kernel.traj (X:=fun _=>ℝ) (d.scalarEulerHistoryKernel h) 0) ∘ₘ
    (μ₀ : Measure ℝ).map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0=>ℝ)).symm).map
      (fun z : ℕ → ℝ=>z 0)=(μ₀ : Measure ℝ)
  rw [Measure.map_comp _ _ (by fun_prop)]
  have hk : (Kernel.traj (X:=fun _=>ℝ) (d.scalarEulerHistoryKernel h) 0).map (fun z=>z 0)=
      Kernel.deterministic (fun z : (i : Finset.Iic 0) → ℝ=>z ⟨0,by simp⟩) (by fun_prop) := by
    change (Kernel.traj (X:=fun _=>ℝ) (d.scalarEulerHistoryKernel h) 0).map
      ((fun z : (i : Finset.Iic 0) → ℝ=>z ⟨0,by simp⟩) ∘ frestrictLe 0)=_
    rw [Kernel.map_comp_right _ (measurable_frestrictLe 0) (by fun_prop),
      Kernel.traj_map_frestrictLe_of_le (le_refl 0)]
    rw [Kernel.deterministic_map]
    rfl
    fun_prop
  rw [hk,Measure.deterministic_comp_eq_map,Measure.map_map (by fun_prop) (by fun_prop)]
  change (μ₀ : Measure ℝ).map (fun x=>x)=(μ₀ : Measure ℝ)
  exact Measure.map_id'

/-- The regular conditional distribution of the next coordinate is the
Gaussian transition constructed above; it is not an assumed Markov property. -/
theorem scalarEulerTrajectoryLaw_condDistrib (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    condDistrib (fun z : ℕ → ℝ=>z (n+1)) (frestrictLe n)
        (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
      =ᵐ[((d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)).map (frestrictLe n))]
        d.scalarEulerHistoryKernel h n :=
  Kernel.condDistrib_trajMeasure

theorem scalarEulerLaw_succ (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    (d.scalarEulerLaw h μ₀ (n+1) : Measure ℝ)=
      d.scalarEulerKernel ((n:ℝ)*h) h ∘ₘ (d.scalarEulerLaw h μ₀ n : Measure ℝ) := by
  let P := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
  have he := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X:=fun _=>ℝ) (μ₀:=(μ₀ : Measure ℝ)) (κ:=d.scalarEulerHistoryKernel h) (a:=n)
  have hh := congrArg (fun ν : Measure (((i : Finset.Iic n) → ℝ) × ℝ)=>ν.snd) he
  rw [Measure.snd_compProd,Measure.snd,Measure.map_map measurable_snd (by fun_prop)] at hh
  change ((d.scalarEulerHistoryKernel h n) ∘ₘ P.map (frestrictLe n))=
    P.map (fun z=>z (n+1)) at hh
  change P.map (fun z=>z (n+1))=_
  rw [← hh]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hs (Kernel.measurable _).aemeasurable]
  change _=∫⁻ a,((d.scalarEulerKernel ((n:ℝ)*h) h) a) s ∂(P.map (fun z=>z n))
  rw [lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop),
    lintegral_map (Kernel.measurable_coe _ hs) (by fun_prop)]
  rfl

/-- The density is computed from the preceding marginal of the SAME
trajectory law, not from a separately chosen family of probabilities. -/
def scalarEulerDensity (d : OriginalLSVCoefficientValues) (h : ℝ)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) : ℝ → ℝ :=
  scalarGaussianMixtureDensity (d.scalarEulerLaw h μ₀ n)
    (fun x=>x-h*d.scalarEulerVariance ((n:ℝ)*h) h x/2)
    (fun x=>Real.toNNReal (h*d.scalarEulerVariance ((n:ℝ)*h) h x))

theorem scalarEulerDensity_properties (d : OriginalLSVCoefficientValues)
    (h : ℝ) (hh : 0<h) (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    Continuous (d.scalarEulerDensity h μ₀ n) ∧
    (∀ x,0<d.scalarEulerDensity h μ₀ n x) ∧
    volume.withDensity (fun x=>ENNReal.ofReal (d.scalarEulerDensity h μ₀ n x))=
      (d.scalarEulerLaw h μ₀ (n+1) : Measure ℝ) := by
  have hm := d.scalarEulerVariance_measurable ((n:ℝ)*h) h
  have hm' : Measurable (fun x=>x-h*d.scalarEulerVariance ((n:ℝ)*h) h x/2) := by fun_prop
  have hv' : Measurable (fun x=>Real.toNNReal (h*d.scalarEulerVariance ((n:ℝ)*h) h x)) := by fun_prop
  have hc : 0<h*d.amin := mul_pos hh d.amin_pos
  have hv := fun x=>(d.scalarEulerKernel_variance_bounds ((n:ℝ)*h) h hh x).1
  refine ⟨scalarGaussianMixtureDensity_continuous _ _ _ hm' hv' _ hc hv,
    scalarGaussianMixtureDensity_pos _ _ _ hm' hv' _ hc hv,?_⟩
  rw [d.scalarEulerLaw_succ]
  exact scalarGaussianMixtureDensity_law _ _ _ hm' hv' _ hc hv

end OriginalLSVCoefficientValues
end
end LSV
