import LSV.PlanarCenteredProductMartingale

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- Identify the centered raw generator product using the actual coordinate
increments. All integrability is pathwise L1 of the original coefficients;
no moment of the initial coordinates is required. -/
theorem pathCenteredProductGeneratorCompensated_eq
    (c:PlanarCoefficientField) (T:ℝ) (hT:0≤T) (i j:Fin 2)
    (u:C(Icc (0:ℝ) T,ℝ×ℝ)) (t:Icc (0:ℝ) T)
    (hbi:IntegrableOn (fun s=>c.drift i (s,u (scalarTimeClamp T hT s))) (Ioc 0 T))
    (hbj:IntegrableOn (fun s=>c.drift j (s,u (scalarTimeClamp T hT s))) (Ioc 0 T))
    (hcov:IntegrableOn (fun s=>c.covariance (coordinateCovarianceIndex i j)
      (s,u (scalarTimeClamp T hT s))) (Ioc 0 T)) :
    c.pathCenteredProductGeneratorCompensated T hT i j t u=
      (planarPathCoordinate i (u t)-planarPathCoordinate i (u ⟨0,le_rfl,hT⟩))*
        (planarPathCoordinate j (u t)-planarPathCoordinate j (u ⟨0,le_rfl,hT⟩))-
      ∫s in Ioc 0 t.1,
        (planarPathCoordinate i (u (scalarTimeClamp T hT s))-planarPathCoordinate i (u ⟨0,le_rfl,hT⟩))*
          c.drift j (s,u (scalarTimeClamp T hT s))+
        (planarPathCoordinate j (u (scalarTimeClamp T hT s))-planarPathCoordinate j (u ⟨0,le_rfl,hT⟩))*
          c.drift i (s,u (scalarTimeClamp T hT s))+
        c.covariance (coordinateCovarianceIndex i j) (s,u (scalarTimeClamp T hT s)) := by
  let X:=fun s=>planarPathCoordinate i (u (scalarTimeClamp T hT s))
  let Y:=fun s=>planarPathCoordinate j (u (scalarTimeClamp T hT s))
  let a:=planarPathCoordinate i (u ⟨0,le_rfl,hT⟩)
  let b:=planarPathCoordinate j (u ⟨0,le_rfl,hT⟩)
  let F:=fun s=>c.drift i (s,u (scalarTimeClamp T hT s))
  let G:=fun s=>c.drift j (s,u (scalarTimeClamp T hT s))
  let B:=fun s=>c.covariance (coordinateCovarianceIndex i j) (s,u (scalarTimeClamp T hT s))
  have hFt:IntegrableOn F (Ioc 0 t.1):=hbi.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hGt:IntegrableOn G (Ioc 0 t.1):=hbj.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hBt:IntegrableOn B (Ioc 0 t.1):=hcov.mono_set (Ioc_subset_Ioc le_rfl t.2.2)
  have hX:Continuous X := (planarPathCoordinate_continuous i).comp (u.continuous.comp (scalarTimeClamp T hT).continuous)
  have hY:Continuous Y := (planarPathCoordinate_continuous j).comp (u.continuous.comp (scalarTimeClamp T hT).continuous)
  have hXG:=hGt.continuousOn_mul_of_subset hX.continuousOn isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hYF:=hFt.continuousOn_mul_of_subset hY.continuousOn isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hraw:IntegrableOn (fun s=>X s*G s+Y s*F s+B s) (Ioc 0 t.1):=(hXG.add hYF).add hBt
  have hsub:IntegrableOn (fun s=>(X s*G s+Y s*F s+B s)-a*G s) (Ioc 0 t.1):=hraw.sub (hGt.const_mul a)
  have hi : (∫s in Ioc 0 t.1,(X s-a)*G s+(Y s-b)*F s+B s)=
      (∫s in Ioc 0 t.1,X s*G s+Y s*F s+B s)-a*(∫s in Ioc 0 t.1,G s)-b*(∫s in Ioc 0 t.1,F s) := by
    have he:(fun s=>(X s-a)*G s+(Y s-b)*F s+B s)=
        (fun s=>((X s*G s+Y s*F s+B s)-a*G s)-b*F s) := by funext s; ring
    rw [he]
    have he₁:=integral_sub hsub (hFt.const_mul b)
    have he₂:=integral_sub hraw (hGt.const_mul a)
    exact he₁.trans (by rw [he₂,integral_const_mul,integral_const_mul])
  have hg : planarPathCoefficientIntegral (c.generator
      (fun z=>planarPathCoordinate i z*planarPathCoordinate j z)) T hT t.1 u=
      ∫s in Ioc 0 t.1,X s*G s+Y s*F s+B s := by
    apply integral_congr_ae
    exact ae_of_all _ (fun s=>c.generator_coordinate_product i j _)
  dsimp only [pathCenteredProductGeneratorCompensated,pathGeneratorCompensated,pathCompensated]
  rw [hg]
  change ((planarPathCoordinate i (u t)*planarPathCoordinate j (u t)-a*b-
      (∫s in Ioc 0 t.1,X s*G s+Y s*F s+B s))-
      a*(planarPathCoordinate j (u t)-b-(∫s in Ioc 0 t.1,G s)))-
      b*(planarPathCoordinate i (u t)-a-(∫s in Ioc 0 t.1,F s))=
    (planarPathCoordinate i (u t)-a)*(planarPathCoordinate j (u t)-b)-
      (∫s in Ioc 0 t.1,(X s-a)*G s+(Y s-b)*F s+B s)
  rw [hi]
  ring

end PlanarCoefficientField
end
end LSV
