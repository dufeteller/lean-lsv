import LSV.Classical.WholeSpaceGaussianStoppedDriftTightness
import LSV.Classical.WholeSpaceGaussianStoppedMartingaleTightness
import LSV.GaussianInitialPathTightness
import LSV.TightnessPathAssembly

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- Tightness of the full planar stopped paths, assembled from the
constructed initial, drift and martingale components of the same SDE law. -/
theorem localizedGaussian_exit_stopped_paths_isTight
    (H : WholeSpaceGeneratorFluxes C) (hlampos : 0<lam)
    (hi₀ : Integrable (fun z:ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀:Measure (ℝ×ℝ)))
    (ε : ℕ→ℝ) (hε : ∀m,0<ε m) (hε₁ : ∀m,ε m≤1) (n : ℕ→ℕ)
    (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hinit : ∀m,(P m).map (fun u=>u ⟨0,⟨le_rfl,hT.le⟩⟩)=spatialGaussianSmoothedLaw μ₀ (ε m))
    (hS : ∀m,d.HasPlanarBrownianPathSDE hT.le (C.localizedGaussianField H (ε m) (4*n m+3)) (P m))
    (hd : ∀m,∀s:Icc (0:ℝ) d.T,planarKilledLaw d.T (P m) (2*((n m:ℝ)+1)) s≤
      (C.timeGaussianLaw (ε m) s.1:Measure (ℝ×ℝ))) :
    IsTightMeasureSet (range (fun m=>(P m:Measure _).map
      (planarExitStoppedPath d.T hT.le (2*((n m:ℝ)+1))))) := by
  let R := fun m=>2*((n m:ℝ)+1)
  let τ := fun m=>planarPathExit d.T hT.le (R m)
  have hexD (i:Fin 2) := C.localizedGaussian_exists_tight_stopped_drifts H hlampos hi₀ ε hε n P hd i
  choose D hDm hDe hDt using hexD
  have hexI (i:Fin 2) := C.localizedGaussian_exists_tight_stopped_integrals H hlampos hi₀
    ε hε hε₁ n P hS hd i
  choose I hIm hIe hIt using hexI
  let A := fun (i:Fin 2) (m:ℕ) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>
    ContinuousMap.const (Icc (0:ℝ) d.T) (planarPathCoordinate i (u ⟨0,⟨le_rfl,hT.le⟩⟩))
  have hAm (i:Fin 2) (m:ℕ) : Measurable (A i m) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((planarPathCoordinate_continuous i).comp (by fun_prop))
  have hAt (i:Fin 2) : IsTightMeasureSet (range (fun m=>(P m:Measure _).map (A i m))) := by
    have ht := spatialGaussian_initial_constant_paths_isTight d.T hT.le μ₀ ε
      (fun m=>(hε m).le) hε₁ P hinit
    exact isTight_image_continuous P
      (fun _ u=>ContinuousMap.const (Icc (0:ℝ) d.T) (u ⟨0,⟨le_rfl,hT.le⟩⟩))
      (fun _=>by
        apply Continuous.measurable
        apply ContinuousMap.continuous_of_continuous_uncurry
        fun_prop) ht (planarPathProjection d.T i) (planarPathProjection_continuous d.T i)
  let M := fun (i:Fin 2) m u=>scalarStoppedPath (τ m u) (I i m u)
  have hjoint : Continuous (fun w:Icc (0:ℝ) d.T×C(Icc (0:ℝ) d.T,ℝ)=>scalarStoppedPath w.1 w.2) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun w:(Icc (0:ℝ) d.T×C(Icc (0:ℝ) d.T,ℝ))×Icc (0:ℝ) d.T=>
      w.1.2 (min w.2 w.1.1))
    fun_prop
  have hMm (i:Fin 2) (m:ℕ) : Measurable (M i m) :=
    hjoint.measurable.comp ((planarPathExit_measurable d.T hT.le _).prodMk (hIm i m))
  let Z := fun (i:Fin 2) m u=>A i m u+D i m u+M i m u
  have hZm (i:Fin 2) (m:ℕ) : Measurable (Z i m) := ((hAm i m).add (hDm i m)).add (hMm i m)
  have hZt (i:Fin 2) : IsTightMeasureSet (range (fun m=>(P m:Measure _).map (Z i m))) :=
    isTight_image_add P (fun m u=>A i m u+D i m u) (M i)
      (fun m=>(hAm i m).add (hDm i m)) (hMm i)
      (isTight_image_add P (A i) (D i) (hAm i) (hDm i) (hAt i) (hDt i)) (hIt i)
  have ht := isTight_image_planar_join d.T P (Z 0) (Z 1) (hZm 0) (hZm 1) (hZt 0) (hZt 1)
  have heq (m) : (fun u=>(Z 0 m u).prodMk (Z 1 m u))=ᵐ[(P m:Measure _)]
      planarExitStoppedPath d.T hT.le (R m) := by
    filter_upwards [hIe 0 m,hIe 1 m] with u hu₀ hu₁
    apply ContinuousMap.ext
    intro t
    apply Prod.ext
    · have hh := hu₀ (min t (τ m u))
      change planarPathCoordinate 0 (u ⟨0,⟨le_rfl,hT.le⟩⟩)+D 0 m u t+
        I 0 m u (min t (τ m u))=planarPathCoordinate 0 (u (min t (τ m u)))
      rw [hDe]
      exact hh.symm
    · have hh := hu₁ (min t (τ m u))
      change planarPathCoordinate 1 (u ⟨0,⟨le_rfl,hT.le⟩⟩)+D 1 m u t+
        I 1 m u (min t (τ m u))=planarPathCoordinate 1 (u (min t (τ m u)))
      rw [hDe]
      exact hh.symm
  have he : range (fun m=>(P m:Measure _).map (fun u=>(Z 0 m u).prodMk (Z 1 m u)))=
      range (fun m=>(P m:Measure _).map (planarExitStoppedPath d.T hT.le (R m))) := by
    congr 1
    funext m
    exact Measure.map_congr (heq m)
  exact he ▸ ht

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
