import LSV.PlanarCompactTestLocalization

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

theorem planarPathCoordinate_smooth (i:Fin 2) : ContDiff ℝ ∞ (planarPathCoordinate i) := by
  unfold planarPathCoordinate
  split_ifs <;> fun_prop

theorem planarPathCoordinate_partialX (i:Fin 2) :
    partialX (planarPathCoordinate i)=(fun _=>if i=0 then (1:ℝ) else 0) := by
  fin_cases i
  · change partialX (fun z:ℝ×ℝ=>z.1)=(fun _=>1)
    funext z
    simp [partialX,fderiv_fst,fderiv_snd]
  · change partialX (fun z:ℝ×ℝ=>z.2)=(fun _=>0)
    funext z
    simp [partialX,fderiv_fst,fderiv_snd]

theorem planarPathCoordinate_partialY (i:Fin 2) :
    partialY (planarPathCoordinate i)=(fun _=>if i=0 then (0:ℝ) else 1) := by
  fin_cases i
  · change partialY (fun z:ℝ×ℝ=>z.1)=(fun _=>0)
    funext z
    simp [partialY,fderiv_fst,fderiv_snd]
  · change partialY (fun z:ℝ×ℝ=>z.2)=(fun _=>1)
    funext z
    simp [partialY,fderiv_fst,fderiv_snd]

namespace PlanarCoefficientField

/-- The physical covariance, with the same mixed entry for (0,1) and (1,0). -/
def coordinateCovarianceIndex (i j:Fin 2) : Fin 3 :=
  if i=0 then (if j=0 then 0 else 1) else (if j=0 then 1 else 2)

theorem generator_coordinate (c:PlanarCoefficientField) (i:Fin 2) (w:ℝ×(ℝ×ℝ)) :
    c.generator (planarPathCoordinate i) w=c.drift i w := by
  rw [c.generator_formula,planarPathCoordinate_partialX,planarPathCoordinate_partialY]
  fin_cases i <;> simp [partialX,partialY]

/-- The carré-du-champ product identity is algebraic and requires no
boundedness or continuity of the coefficients. -/
theorem generator_smooth_product (c:PlanarCoefficientField)
    (φ ψ:ℝ×ℝ→ℝ) (hφ:ContDiff ℝ ∞ φ) (hψ:ContDiff ℝ ∞ ψ) (w:ℝ×(ℝ×ℝ)) :
    c.generator (fun z=>φ z*ψ z) w=
      φ w.2*c.generator ψ w+ψ w.2*c.generator φ w+
      c.covariance 0 w*partialX φ w.2*partialX ψ w.2+
      c.covariance 1 w*(partialX φ w.2*partialY ψ w.2+partialY φ w.2*partialX ψ w.2)+
      c.covariance 2 w*partialY φ w.2*partialY ψ w.2 := by
  rw [c.generator_formula,c.generator_formula,c.generator_formula,
    partialXX_smooth_mul φ ψ hφ hψ,partialYX_smooth_mul φ ψ hφ hψ,
    partialYY_smooth_mul φ ψ hφ hψ,partialX_smooth_mul φ ψ hφ hψ,
    partialY_smooth_mul φ ψ hφ hψ]
  ring

theorem generator_coordinate_product (c:PlanarCoefficientField) (i j:Fin 2) (w:ℝ×(ℝ×ℝ)) :
    c.generator (fun z=>planarPathCoordinate i z*planarPathCoordinate j z) w=
      planarPathCoordinate i w.2*c.drift j w+planarPathCoordinate j w.2*c.drift i w+
        c.covariance (coordinateCovarianceIndex i j) w := by
  rw [c.generator_smooth_product _ _ (planarPathCoordinate_smooth i) (planarPathCoordinate_smooth j),
    c.generator_coordinate,c.generator_coordinate,planarPathCoordinate_partialX,
    planarPathCoordinate_partialX,planarPathCoordinate_partialY,planarPathCoordinate_partialY]
  fin_cases i <;> fin_cases j <;> simp [coordinateCovarianceIndex]

theorem pathGeneratorCompensated_coordinate (c:PlanarCoefficientField)
    (T:ℝ) (hT:0≤T) (i:Fin 2) :
    c.pathGeneratorCompensated (planarPathCoordinate i) T hT=c.pathCompensated T hT i := by
  funext t u
  simp only [pathGeneratorCompensated,pathCompensated]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun s=>c.generator_coordinate i _)

end PlanarCoefficientField
end
end LSV
