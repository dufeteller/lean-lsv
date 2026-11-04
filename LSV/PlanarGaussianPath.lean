import LSV.PlanarGaussianChain
import LSV.ScalarPolygonalPath
import LSV.ScalarEulerUnitPath

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- The coordinatewise polygonal interpolation of the actual discrete
planar chain, using the same vertices in both coordinates. -/
def planarPolygonalPath (T : ℝ) (N : ℕ) (h : ℝ) (z : ℕ→ℝ×ℝ) : C(Icc (0:ℝ) T,ℝ×ℝ) :=
  (scalarPolygonalPath T N h (fun k=>(z k).1)).prodMk
    (scalarPolygonalPath T N h (fun k=>(z k).2))

theorem planarPolygonalPath_continuous (T : ℝ) (N : ℕ) (h : ℝ) :
    Continuous (planarPolygonalPath T N h) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : (ℕ→ℝ×ℝ)×Icc (0:ℝ) T=>
    (scalarPolygonal N h (fun k=>(w.1 k).1) w.2,
     scalarPolygonal N h (fun k=>(w.1 k).2) w.2))
  exact ((scalarPolygonal_joint_continuous N h).comp
    ((continuous_pi (fun k=>(continuous_apply k).fst.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))).prodMk
    ((scalarPolygonal_joint_continuous N h).comp
      ((continuous_pi (fun k=>(continuous_apply k).snd.comp continuous_fst)).prodMk
        (continuous_subtype_val.comp continuous_snd)))

theorem planarPolygonalPath_grid (T : ℝ) (N n : ℕ) (hn : n≤N)
    (h : ℝ) (hh : h≠0) (z : ℕ→ℝ×ℝ) (ht : (n:ℝ)*h∈Icc 0 T) :
    planarPolygonalPath T N h z ⟨(n:ℝ)*h,ht⟩=z n := by
  apply Prod.ext
  · exact scalarPolygonal_grid N n hn h hh (fun k=>(z k).1)
  · exact scalarPolygonal_grid N n hn h hh (fun k=>(z k).2)

/-- A genuine probability on continuous planar paths, built by pushing
forward the already constructed Gaussian-chain law. -/
def planarGaussianContinuousLaw (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (N : ℕ) (h : ℝ) :
    ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ) :=
  (planarGaussianTrajectoryLaw d μ₀).map (planarPolygonalPath T N h)

theorem planarGaussianContinuousLaw_grid (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (N n : ℕ) (hn : n≤N)
    (h : ℝ) (hh : h≠0) (ht : (n:ℝ)*h∈Icc 0 T) :
    (planarGaussianContinuousLaw d μ₀ T N h).map (fun f=>f ⟨(n:ℝ)*h,ht⟩)=
      planarGaussianMarginal d μ₀ n := by
  apply Subtype.ext
  change ((planarGaussianTrajectoryLaw d μ₀ : Measure (ℕ→ℝ×ℝ)).map
    (planarPolygonalPath T N h)).map (fun f=>f ⟨(n:ℝ)*h,ht⟩)=_
  rw [Measure.map_map (ContinuousMap.measurable_eval _)
    (planarPolygonalPath_continuous T N h).measurable]
  congr 1
  funext z
  exact planarPolygonalPath_grid T N n hn h hh z ht

theorem planarGaussianContinuousLaw_initial (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (hT : 0≤T)
    (N : ℕ) (h : ℝ) (hh : h≠0) :
    (planarGaussianContinuousLaw d μ₀ T N h).map (fun f=>f ⟨0,⟨le_rfl,hT⟩⟩)=μ₀ := by
  simpa only [Nat.cast_zero,zero_mul,planarGaussianMarginal_zero] using
    planarGaussianContinuousLaw_grid d μ₀ T N 0 (Nat.zero_le _) h hh (by simpa using hT)

/-- Rescaling preserves the same path and its initial value. -/
def planarPathToUnit (T : ℝ) (hT : 0<T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : C(ScalarUnitTime,ℝ×ℝ) :=
  f.comp (scalarTimeScale T hT)

def planarPathFromUnit (T : ℝ) (hT : 0<T) (f : C(ScalarUnitTime,ℝ×ℝ)) : C(Icc (0:ℝ) T,ℝ×ℝ) :=
  f.comp (scalarTimeUnscale T hT)

theorem planarPathToUnit_continuous (T : ℝ) (hT : 0<T) : Continuous (planarPathToUnit T hT) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : C(Icc (0:ℝ) T,ℝ×ℝ)×ScalarUnitTime=>w.1 (scalarTimeScale T hT w.2))
  fun_prop

theorem planarPathFromUnit_continuous (T : ℝ) (hT : 0<T) : Continuous (planarPathFromUnit T hT) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : C(ScalarUnitTime,ℝ×ℝ)×Icc (0:ℝ) T=>w.1 (scalarTimeUnscale T hT w.2))
  fun_prop

theorem planarPathFromUnit_toUnit (T : ℝ) (hT : 0<T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    planarPathFromUnit T hT (planarPathToUnit T hT f)=f := by
  apply ContinuousMap.ext
  intro t
  change f (scalarTimeScale T hT (scalarTimeUnscale T hT t))=f t
  congr 1
  apply Subtype.ext
  change T*(t.1/T)=t.1
  field_simp

/-- The same finite-mesh law on the unit-time path space. -/
def planarGaussianUnitLaw (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (hT : 0<T) (N : ℕ) (h : ℝ) :
    ProbabilityMeasure C(ScalarUnitTime,ℝ×ℝ) :=
  (planarGaussianContinuousLaw d μ₀ T N h).map (planarPathToUnit T hT)

theorem planarGaussianUnitLaw_initial (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (hT : 0<T) (N : ℕ) (h : ℝ) (hh : h≠0) :
    (planarGaussianUnitLaw d μ₀ T hT N h).map (fun f=>f ⟨0,by norm_num⟩)=μ₀ := by
  have hi:=planarGaussianContinuousLaw_initial d μ₀ T hT.le N h hh
  apply Subtype.ext
  change ((planarGaussianContinuousLaw d μ₀ T N h : Measure _).map
    (planarPathToUnit T hT)).map (fun f=>f ⟨0,by norm_num⟩)=(μ₀ : Measure (ℝ×ℝ))
  rw [Measure.map_map (ContinuousMap.measurable_eval _) (planarPathToUnit_continuous T hT).measurable]
  convert congrArg (fun ν : ProbabilityMeasure (ℝ×ℝ)=>(ν : Measure (ℝ×ℝ))) hi using 1
  congr 1
  funext f
  change f ⟨T*0,_⟩=f ⟨0,_⟩
  congr 1
  apply Subtype.ext
  ring

theorem planarGaussianUnitLaw_fromUnit (d : ℕ→PlanarGaussianStep)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (T : ℝ) (hT : 0<T) (N : ℕ) (h : ℝ) :
    (planarGaussianUnitLaw d μ₀ T hT N h).map (planarPathFromUnit T hT)=
      planarGaussianContinuousLaw d μ₀ T N h := by
  apply Subtype.ext
  change ((planarGaussianContinuousLaw d μ₀ T N h : Measure _).map
    (planarPathToUnit T hT)).map (planarPathFromUnit T hT)=_
  rw [Measure.map_map (planarPathFromUnit_continuous T hT).measurable
    (planarPathToUnit_continuous T hT).measurable]
  have he : planarPathFromUnit T hT ∘ planarPathToUnit T hT=id:=
    funext (planarPathFromUnit_toUnit T hT)
  rw [he]
  exact Measure.map_id

end
end LSV
