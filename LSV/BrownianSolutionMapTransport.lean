import LSV.BrownianInputLaw
import LSV.MeasurableSolutionLawTransfer

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A stopped continuous-path version of an adapted process has a version
measurable in the original past sigma-algebra. This statement does not require
the original probability space or filtration to be complete. -/
theorem adapted_stopped_path_version {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (T : ℝ)
    (ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (W : Icc (0:ℝ) T → Ω → ℝ) (hW : StronglyAdapted ℱ W)
    (B : Ω → C(Icc (0:ℝ) T,ℝ)) (hb : ∀ᵐ ω ∂μ,∀ t,B ω t=W t ω)
    (t : Icc (0:ℝ) T) :
    ∃ Bt : Ω → C(Icc (0:ℝ) T,ℝ),Measurable[ℱ t] Bt ∧
      (fun ω => scalarStoppedPath t (B ω))=ᵐ[μ]Bt := by
  obtain ⟨R,hR,hRe⟩ := continuousPath_process_decoder T
  have hm : Measurable[ℱ t] (fun ω u => W (min u t) ω) := by
    letI : MeasurableSpace Ω := ℱ t
    apply measurable_pi_iff.mpr
    intro u
    exact ((hW (min u t)).mono (ℱ.mono (min_le_right u t))).measurable
  refine ⟨fun ω => R (fun u => W (min u t) ω),hR.comp hm,?_⟩
  filter_upwards [hb] with ω hω
  exact (hRe (scalarStoppedPath t (B ω))).symm.trans
    (congrArg R (funext (fun u => hω (min u t))))

/-- Past-only coordinate factors transfer to the actual target filtration,
up to a null set, rather than merely to an abstract sigma-algebra of inputs. -/
theorem continuous_solution_adapted_factor_transfer {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (μ : Measure Ω) (ν : Measure Ω')
    (T : ℝ) (hT : 0≤T)
    (I : Ω → ℝ × C(Icc (0:ℝ) T,ℝ)) (hI : Measurable I)
    (𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω'))
    (ζ : Ω' → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (V : Icc (0:ℝ) T → Ω' → ℝ) (hV : StronglyAdapted 𝒢 V)
    (C : Ω' → C(Icc (0:ℝ) T,ℝ)) (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω)
    (hJ : HasLaw (fun ω => (ζ ω,C ω)) (μ.map I) ν)
    (F : ℝ × C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ)) (hF : Measurable F)
    (t : Icc (0:ℝ) T) (f : ℝ × C(Icc (0:ℝ) T,ℝ) → ℝ) (hf : Measurable f)
    (he : ∀ᵐ ω ∂μ,F (I ω) t=f ((I ω).1,scalarStoppedPath t (I ω).2)) :
    AEStronglyMeasurable[𝒢 t] (fun ω => F (ζ ω,C ω) t) ν := by
  have hs : MeasurableSet {u : ℝ × C(Icc (0:ℝ) T,ℝ) |
      F u t=f (u.1,scalarStoppedPath t u.2)} :=
    measurableSet_eq_fun ((ContinuousMap.measurable_eval t).comp hF)
      (hf.comp (measurable_fst.prodMk
        ((scalarStoppedPath_continuous t).measurable.comp measurable_snd)))
  have hin : ∀ᵐ u ∂μ.map I,F u t=f (u.1,scalarStoppedPath t u.2) :=
    (ae_map_iff hI.aemeasurable hs).mpr he
  rw [← hJ.map_eq] at hin
  have hout := ae_of_ae_map hJ.aemeasurable hin
  obtain ⟨Ct,hCt,hCte⟩ := adapted_stopped_path_version ν T 𝒢 V hV C hc t
  refine ⟨fun ω => f (ζ ω,Ct ω),
    (hf.comp ((hζ.mono (𝒢.mono t.2.1) le_rfl).prodMk hCt)).stronglyMeasurable,?_⟩
  filter_upwards [hout,hCte] with ω hω heω
  exact hω.trans (congrArg (fun z => f (ζ ω,z)) heω)

/-- A factorization of the canonical scalar solution transports to any
admissible Brownian input. The initial state and the same driving noise are
recovered from the transported path. The conclusion deliberately stops short
of asserting that its actual stochastic integral has already been transported. -/
theorem brownian_solution_map_transport {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ) (hT : 0≤T) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ))
    (W : Icc (0:ℝ) T → C(Icc (0:ℝ) T,ℝ) → ℝ)
    (hW : FiniteHorizonBrownian T hT (P:Measure _) (scalarNaturalPathFiltration T) W)
    (B : C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ)) (hB : Measurable B)
    (hb : ∀ᵐ z ∂(P:Measure _),∀ t,B z t=W t z)
    (F : ℝ × C(Icc (0:ℝ) T,ℝ) → C(Icc (0:ℝ) T,ℝ)) (hF : Measurable F)
    (he : ∀ᵐ z ∂(P:Measure _),F (z ⟨0,le_rfl,hT⟩,B z)=z)
    (hpast : ∀ t,∃ f : ℝ × C(Icc (0:ℝ) T,ℝ) → ℝ,Measurable f ∧
      ∀ᵐ z ∂(P:Measure _),F (z ⟨0,le_rfl,hT⟩,B z) t=
        f (z ⟨0,le_rfl,hT⟩,scalarStoppedPath t (B z)))
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (𝒢 : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω))
    (ζ : Ω → ℝ) (hζ : Measurable[𝒢 ⟨0,le_rfl,hT⟩] ζ)
    (hinit : IdentDistrib (fun z : C(Icc (0:ℝ) T,ℝ) => z ⟨0,le_rfl,hT⟩) ζ (P:Measure _) ν)
    (V : Icc (0:ℝ) T → Ω → ℝ) (hV : FiniteHorizonBrownian T hT ν 𝒢 V)
    (C : Ω → C(Icc (0:ℝ) T,ℝ)) (hC : Measurable C)
    (hc : ∀ᵐ ω ∂ν,∀ t,C ω t=V t ω) :
    HasLaw (fun ω => F (ζ ω,C ω)) (P:Measure _) ν ∧
    (∀ᵐ ω ∂ν,F (ζ ω,C ω) ⟨0,le_rfl,hT⟩=ζ ω) ∧
    (∀ᵐ ω ∂ν,∀ t,W t (F (ζ ω,C ω))=V t ω) ∧
    (∀ t,AEStronglyMeasurable[𝒢 t] (fun ω => F (ζ ω,C ω) t) ν) := by
  let I := fun z : C(Icc (0:ℝ) T,ℝ) => (z ⟨0,le_rfl,hT⟩,B z)
  have hI : Measurable I := (ContinuousMap.measurable_eval _).prodMk hB
  have hξ : Measurable[scalarNaturalPathFiltration T ⟨0,le_rfl,hT⟩]
      (fun z : C(Icc (0:ℝ) T,ℝ) => z ⟨0,le_rfl,hT⟩) :=
    (scalarPathPast_stronglyMeasurable _ _ (by fun_prop) (fun z w hw => hw _ le_rfl)).measurable
  have hJ := hW.input_hasLaw hV _ hξ ζ hζ hinit B hB hb C hC hc
  have hX : HasLaw (fun ω => F (ζ ω,C ω)) (P:Measure _) ν := by
    have hl := measurable_factor_law_transfer (P:Measure _) ν I hI _ hJ
      id measurable_id F hF
      (show id=ᵐ[(P:Measure _)](F ∘ I) from
        (show (F ∘ I)=ᵐ[(P:Measure _)]id from he).symm)
    simpa only [Measure.map_id,Function.comp_def,id_eq] using hl
  have hr := measurable_factor_input_recovery (P:Measure _) ν I hI _ hJ F hF he
  have hb' := hb
  rw [← hX.map_eq] at hb'
  have hwb := ae_of_ae_map hX.aemeasurable hb'
  refine ⟨hX,?_,?_,?_⟩
  · filter_upwards [hr] with ω hω
    exact congrArg Prod.fst hω
  · filter_upwards [hr,hwb,hc] with ω hrω hwbω hcω
    intro t
    exact (hwbω t).symm.trans
      ((congrArg (fun u : ℝ × C(Icc (0:ℝ) T,ℝ) => u.2 t) hrω).trans (hcω t))
  · intro t
    obtain ⟨f,hf,hfe⟩ := hpast t
    exact continuous_solution_adapted_factor_transfer (P:Measure _) ν T hT I hI
      𝒢 ζ hζ V hV.stronglyAdapted C hc hJ F hF t f hf hfe

end
end LSV
