import LSV.BrownianFiniteLaws
import LSV.ContinuousPathLaw

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {T : ℝ} {hT : 0≤T} {μ : Measure Ω} {ν : Measure Ω'}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
  {𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω')}
  {W : Icc (0:ℝ) T → Ω → ℝ} {V : Icc (0:ℝ) T → Ω' → ℝ}

/-- Brownian continuous-path versions have the same Borel law. -/
theorem FiniteHorizonBrownian.path_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) : IdentDistrib B C μ ν :=
  continuousPath_identDistrib_of_versions μ ν T _ _
    (hW.process_identDistrib hV) B hB hb C hC hc

/-- Initial data measurable at time zero are independent of the Brownian
path as a continuous-path-valued random variable. -/
theorem FiniteHorizonBrownian.indep_initial_path
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (B : Ω → C(Icc (0:ℝ) T,ℝ))
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω) : IndepFun ξ B μ :=
  indepFun_continuousPath_of_version μ T ξ _ (hW.indep_initial_process ξ hξ) B hb

/-- Every admissible initial/Brownian pair has the same input law as any
other pair with the same initial law. Independence is proved from the
filtration, rather than added as a new assumption; no initial moment is needed. -/
theorem FiniteHorizonBrownian.input_identDistrib
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (ζ : Ω' → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hξη : IdentDistrib ξ ζ μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    IdentDistrib (fun ω => (ξ ω,B ω)) (fun ω => (ζ ω,C ω)) μ ν := by
  have hmξ := hξ.mono (ℱ.le _) le_rfl
  have hmζ := hζ.mono (𝒢.le _) le_rfl
  refine ⟨(hmξ.prodMk hB).aemeasurable,(hmζ.prodMk hC).aemeasurable,?_⟩
  rw [(hW.indep_initial_path ξ hξ B hb).map_prod_eq_prod_map_map
      hmξ.aemeasurable hB.aemeasurable,
    (hV.indep_initial_path ζ hζ C hc).map_prod_eq_prod_map_map
      hmζ.aemeasurable hC.aemeasurable,
    hξη.map_eq,(hW.path_identDistrib hV B hB hb C hC hc).map_eq]

/-- The law identity in the form needed by measurable solution transport. -/
theorem FiniteHorizonBrownian.input_hasLaw
    (hW : FiniteHorizonBrownian T hT μ ℱ W)
    (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (ξ : Ω → ℝ) (hξ : Measurable[ℱ ⟨0,le_rfl,hT⟩] ξ)
    (ζ : Ω' → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hξη : IdentDistrib ξ ζ μ ν)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    HasLaw (fun ω => (ζ ω,C ω)) (μ.map (fun ω => (ξ ω,B ω))) ν := by
  have h := hW.input_identDistrib hV ξ hξ ζ hζ hξη B hB hb C hC hc
  exact ⟨h.aemeasurable_snd,h.map_eq.symm⟩

end
end LSV
