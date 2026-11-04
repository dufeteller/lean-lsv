import LSV.ScalarPolygonalMoments
import LSV.ContinuousPathGridCompactness

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

def scalarTimeScale (T : ℝ) (hT : 0<T) : C(ScalarUnitTime,Icc (0:ℝ) T) :=
  ⟨fun u=>⟨T*u.1,⟨mul_nonneg hT.le u.property.1,by nlinarith [u.property.2]⟩⟩,
    by fun_prop⟩

def scalarTimeUnscale (T : ℝ) (hT : 0<T) : C(Icc (0:ℝ) T,ScalarUnitTime) :=
  ⟨fun t=>⟨t.1/T,⟨div_nonneg t.property.1 hT.le,(div_le_one hT).mpr t.property.2⟩⟩,
    by fun_prop⟩

def scalarPathToUnit (T : ℝ) (hT : 0<T) (f : C(Icc (0:ℝ) T,ℝ)) : C(ScalarUnitTime,ℝ) :=
  f.comp (scalarTimeScale T hT)

def scalarPathFromUnit (T : ℝ) (hT : 0<T) (f : C(ScalarUnitTime,ℝ)) : C(Icc (0:ℝ) T,ℝ) :=
  f.comp (scalarTimeUnscale T hT)

theorem scalarPathToUnit_continuous (T : ℝ) (hT : 0<T) : Continuous (scalarPathToUnit T hT) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Icc (0:ℝ) T,ℝ) × ScalarUnitTime=>z.1 (scalarTimeScale T hT z.2))
  fun_prop

theorem scalarPathFromUnit_continuous (T : ℝ) (hT : 0<T) : Continuous (scalarPathFromUnit T hT) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(ScalarUnitTime,ℝ) × Icc (0:ℝ) T=>z.1 (scalarTimeUnscale T hT z.2))
  fun_prop

theorem scalarPathFromUnit_toUnit (T : ℝ) (hT : 0<T) (f : C(Icc (0:ℝ) T,ℝ)) :
    scalarPathFromUnit T hT (scalarPathToUnit T hT f)=f := by
  ext t
  change f (scalarTimeScale T hT (scalarTimeUnscale T hT t))=f t
  congr 1
  apply Subtype.ext
  change T*(t.1/T)=t.1
  field_simp

namespace OriginalLSVCoefficientValues

/-- The mesh tends to zero and covers exactly the original time interval. -/
def scalarEulerMesh (d : OriginalLSVCoefficientValues) (n : ℕ) : ℝ := d.T/(n+1:ℕ)

theorem scalarEulerMesh_tendsto_zero (d : OriginalLSVCoefficientValues) :
    Tendsto d.scalarEulerMesh atTop (𝓝 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat d.T).comp (tendsto_add_atTop_nat 1)

theorem scalarEulerMesh_pos (d : OriginalLSVCoefficientValues) (hT : 0<d.T) (n : ℕ) :
    0<d.scalarEulerMesh n := div_pos hT (by positivity)

theorem scalarEulerMesh_covers (d : OriginalLSVCoefficientValues) (n : ℕ) :
    (n+1:ℕ)*d.scalarEulerMesh n=d.T := by
  dsimp [scalarEulerMesh]
  field_simp

def scalarEulerUnitLaw (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) : ProbabilityMeasure C(ScalarUnitTime,ℝ) :=
  (d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀).map (scalarPathToUnit d.T hT)

theorem scalarEulerUnitLaw_initial (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    (d.scalarEulerUnitLaw hT μ₀ n).map (fun f=>f ⟨0,by norm_num⟩)=μ₀ := by
  have hi := d.scalarEulerContinuousLaw_initial hT.le (n+1) (d.scalarEulerMesh n)
    (d.scalarEulerMesh_pos hT n).ne' μ₀
  apply Subtype.ext
  change ((d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure _).map
    (scalarPathToUnit d.T hT)).map (fun f=>f ⟨0,by norm_num⟩)=(μ₀:Measure ℝ)
  rw [Measure.map_map (ContinuousMap.measurable_eval _) (scalarPathToUnit_continuous d.T hT).measurable]
  convert congrArg (fun ν : ProbabilityMeasure ℝ=>(ν:Measure ℝ)) hi using 1
  congr 1
  funext f
  change f ⟨d.T*0,_⟩=f ⟨0,_⟩
  congr 1
  apply Subtype.ext
  ring

theorem scalarEulerUnitLaw_fourth_moment (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) (s t : ScalarUnitTime) :
    (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂(d.scalarEulerUnitLaw hT μ₀ n:Measure C(ScalarUnitTime,ℝ)))≤
      ENNReal.ofReal ((48*Real.exp (d.amax/2*(1+Real.sqrt d.T))*d.T^2)*(t.1-s.1)^2) := by
  change (∫⁻ f,ENNReal.ofReal ((f t-f s)^4) ∂
    ((d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure C(Icc (0:ℝ) d.T,ℝ)).map
      (scalarPathToUnit d.T hT)))≤_
  rw [lintegral_map (by fun_prop) (scalarPathToUnit_continuous d.T hT).measurable]
  have hb := d.scalarEulerContinuousLaw_fourth_moment (n+1) (d.scalarEulerMesh n)
    (d.scalarEulerMesh_pos hT n) (d.scalarEulerMesh_covers n).ge μ₀
    (scalarTimeScale d.T hT s) (scalarTimeScale d.T hT t)
  convert hb using 1
  · rfl
  · apply congrArg ENNReal.ofReal
    change _=48*Real.exp _*(d.T*t.1-d.T*s.1)^2
    ring

theorem scalarEulerUnitLaw_fromUnit (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (μ₀ : ProbabilityMeasure ℝ) (n : ℕ) :
    (d.scalarEulerUnitLaw hT μ₀ n).map (scalarPathFromUnit d.T hT)=
      d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀ := by
  apply Subtype.ext
  change ((d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀:Measure _).map
    (scalarPathToUnit d.T hT)).map (scalarPathFromUnit d.T hT)=_
  rw [Measure.map_map (scalarPathFromUnit_continuous d.T hT).measurable
    (scalarPathToUnit_continuous d.T hT).measurable]
  have he : scalarPathFromUnit d.T hT ∘ scalarPathToUnit d.T hT=id := by
    funext f
    exact scalarPathFromUnit_toUnit d.T hT f
  rw [he]
  exact Measure.map_id

end OriginalLSVCoefficientValues
end
end LSV
