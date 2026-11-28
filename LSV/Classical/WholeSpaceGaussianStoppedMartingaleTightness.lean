import LSV.Classical.WholeSpaceGaussianUniformStochasticResidual
import LSV.ClippedIntegralPathTightness
import LSV.TightnessUniformApproximation

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The original stopped coordinate martingale laws are tight. A single
family of original integrals is fixed before choosing the truncation; the
SDE coordinate identity identifies all later choices with this family. -/
theorem localizedGaussian_stopped_integral_laws_isTight
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m, ε m≤1) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hS : ∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m))
    (hd : ∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ)))
    (i : Fin 2) (I : ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ))
    (hIm : ∀m,Measurable (I m))
    (hIe : ∀m,∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) d.T,
      planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
        planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
          d.T hT.le t u+I m u t) :
    IsTightMeasureSet (range (fun m=>(P m:Measure _).map
      (fun u=>scalarStoppedPath (planarPathExit d.T hT.le (2*((n m:ℝ)+1)) u) (I m u)))) := by
  letI : Fact ((0:ℝ)≤d.T) := ⟨hT.le⟩
  let τ := fun m=>planarPathExit d.T hT.le (2*((n m:ℝ)+1))
  let X := fun m u=>scalarStoppedPath (τ m u) (I m u)
  have hjoint : Continuous (fun w:Icc (0:ℝ) d.T×C(Icc (0:ℝ) d.T,ℝ)=>
      scalarStoppedPath w.1 w.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w:(Icc (0:ℝ) d.T×C(Icc (0:ℝ) d.T,ℝ))×Icc (0:ℝ) d.T=>
      w.1.2 (min w.2 w.1.1))
    fun_prop
  have hXm (m) : Measurable (X m) := hjoint.measurable.comp
    ((planarPathExit_measurable d.T hT.le _).prodMk (hIm m))
  apply isTight_of_uniform_approximation_in_probability P X hXm
  intro r δ hr hδ
  obtain ⟨K,hK⟩ := C.localizedGaussian_uniform_stochastic_residual H hlampos hi₀ r δ hr hδ
  have hex (m) := hK (ε m) (hε m) (n m) (P m) (hS m) (hd m) i
  choose W J B hW hJe hB hprob using hex
  have heq (m) : ∀ᵐu∂(P m:Measure _),J m u=I m u := by
    filter_upwards [hIe m,hJe m] with u h₀ h₁
    apply ContinuousMap.ext
    intro t
    have hh₀ := h₀ t
    have hh₁ := h₁ t
    linarith
  refine ⟨B,fun m=>(hB m).measurable_integral,?_,?_⟩
  · exact d.clipped_integral_path_laws_isTight hT P
      (fun m=>relativeCompletedFiltration (P m:Measure _) (planarNaturalPathFiltration d.T))
      (fun m t u=>W m u t)
      (fun m s u=>(C.localizedGaussianField H (ε m) (4*n m+3)).covariance
        (if i=0 then 0 else 2) (s,u (scalarTimeClamp d.T hT.le s)))
      τ B (K:ℝ) (Nat.cast_nonneg K) ε hε₁ hB
  · intro m
    have hsub : ∀ᵐu∂(P m:Measure _), u∈{u | r<dist (X m u) (B m u)} →
        u∈{u | r≤‖scalarStoppedPath (τ m u) (J m u)-B m u‖} := by
      filter_upwards [heq m] with u hu
      intro h
      change r≤‖scalarStoppedPath (τ m u) (J m u)-B m u‖
      rw [hu]
      exact le_of_lt (by simpa only [X,dist_eq_norm] using h)
    have hb : (P m:Measure _) {u | r≤‖scalarStoppedPath (τ m u) (J m u)-B m u‖} ≤
        ENNReal.ofReal δ := by
      have hh := ENNReal.ofReal_le_ofReal (hprob m).le
      simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using hh
    exact (measure_mono_ae hsub).trans hb

/-- The needed original integral family and its measurability are extracted
from the already constructed localized SDEs. They are not extra hypotheses
in this assembled stopped-martingale tightness result. -/
theorem localizedGaussian_exists_tight_stopped_integrals
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m, ε m≤1) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hS : ∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m))
    (hd : ∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ))) (i : Fin 2) :
    ∃ I : ℕ→C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ),
      (∀m,Measurable (I m)) ∧
      (∀m,∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) d.T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
            d.T hT.le t u+I m u t) ∧
      IsTightMeasureSet (range (fun m=>(P m:Measure _).map
        (fun u=>scalarStoppedPath (planarPathExit d.T hT.le (2*((n m:ℝ)+1)) u) (I m u)))) := by
  have hex (m) : ∃ I : C(Icc (0:ℝ) d.T,ℝ×ℝ)→C(Icc (0:ℝ) d.T,ℝ),
      Measurable I ∧ (∀ᵐu∂(P m:Measure _),∀t:Icc (0:ℝ) d.T,
        planarPathCoordinate i (u t)=planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩)+
          planarPathCoefficientIntegral ((C.localizedGaussianField H (ε m) (4*n m+3)).drift i)
            d.T hT.le t u+I u t) := by
    obtain ⟨W,B,I,J,_,_,_,hI,hJ,he⟩ := hS m
    fin_cases i
    · exact ⟨I,hI.measurable,he.mono (fun u hu t=>congrArg Prod.fst (hu t))⟩
    · exact ⟨J,hJ.measurable,he.mono (fun u hu t=>congrArg Prod.snd (hu t))⟩
  choose I hIm hIe using hex
  exact ⟨I,hIm,hIe,C.localizedGaussian_stopped_integral_laws_isTight
    H hlampos hi₀ ε hε hε₁ n P hS hd i I hIm hIe⟩

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
