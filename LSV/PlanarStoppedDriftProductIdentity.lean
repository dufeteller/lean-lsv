import LSV.PlanarCenteredProductIdentity
import LSV.DriftCorrectedProductAlgebra
import LSV.StoppedProgressiveL1

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem planar_stopped_coefficient_primitive_eq
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T) (f:ℝ×(ℝ×ℝ)→ℝ)
    (τ:C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (t:Icc (0:ℝ) d.T) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ)) :
    d.progressivePrimitive hT (stoppedIntegrand (fun s v=>f (s.1,v s)) τ) t u=
      planarPathCoefficientIntegral f d.T hT ((min t (τ u):Icc (0:ℝ) d.T):ℝ) u := by
  change (∫r in Ioc 0 t.1,d.progressiveRealExtension hT
    (stoppedIntegrand (fun s v=>f (s.1,v s)) τ) r u)=_
  rw [d.stoppedIntegrand_primitive_prefix]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  dsimp only [progressiveRealExtension]
  rw [scalarTimeClamp_value d.T hT r ⟨hr.1.le,hr.2.trans (min t (τ u)).2.2⟩]

/-- The raw product in the drift-removal theorem is exactly the centered
original generator compensation up to the same stopping time. All
coefficients are stopped integrands, not coefficients along a frozen path. -/
theorem planar_stopped_driftAddedRawProduct_eq
    (d:OriginalLSVCoefficientValues) (hT:0≤d.T) (c:PlanarCoefficientField)
    (V:Fin 2→Icc (0:ℝ) d.T→C(Icc (0:ℝ) d.T,ℝ×ℝ)→ℝ)
    (τ:C(Icc (0:ℝ) d.T,ℝ×ℝ)→Icc (0:ℝ) d.T)
    (i j:Fin 2) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ)) (t:Icc (0:ℝ) d.T)
    (he:∀k s,V k s u=c.pathCompensated d.T hT k s u)
    (hbi:IntegrableOn (fun s=>c.drift i (s,u (scalarTimeClamp d.T hT s))) (Ioc 0 d.T))
    (hbj:IntegrableOn (fun s=>c.drift j (s,u (scalarTimeClamp d.T hT s))) (Ioc 0 d.T))
    (hcov:IntegrableOn (fun s=>c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i j)
      (s,u (scalarTimeClamp d.T hT s))) (Ioc 0 d.T)) :
    d.driftAddedRawProduct hT
      (fun s v=>V i (min s (τ v)) v) (fun s v=>V j (min s (τ v)) v)
      (stoppedIntegrand (fun s v=>c.drift i (s.1,v s)) τ)
      (stoppedIntegrand (fun s v=>c.drift j (s.1,v s)) τ)
      (stoppedIntegrand (fun s v=>c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i j) (s.1,v s)) τ) t u=
      c.pathCenteredProductGeneratorCompensated d.T hT i j (min t (τ u)) u := by
  let U:=fun (k:Fin 2) (s:Icc (0:ℝ) d.T) (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>c.drift k (s.1,v s)
  let D:=fun k=>stoppedIntegrand (U k) τ
  let A:=fun k=>d.progressivePrimitive hT (D k)
  let M:=fun k s v=>V k (min s (τ v)) v
  let q:=fun (s:Icc (0:ℝ) d.T) (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>
    c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i j) (s.1,v s)
  let Q:=stoppedIntegrand q τ
  let Z:=fun (s:Icc (0:ℝ) d.T) (v:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>
    (planarPathCoordinate i (v s)-planarPathCoordinate i (v ⟨0,le_rfl,hT⟩))*c.drift j (s.1,v s)+
    (planarPathCoordinate j (v s)-planarPathCoordinate j (v ⟨0,le_rfl,hT⟩))*c.drift i (s.1,v s)+
    c.covariance (PlanarCoefficientField.coordinateCovarianceIndex i j) (s.1,v s)
  have hA (k:Fin 2) (s:Icc (0:ℝ) d.T) : A k s u=
      planarPathCoefficientIntegral (c.drift k) d.T hT ((min s (τ u):Icc (0:ℝ) d.T):ℝ) u := by
    change (∫r in Ioc 0 s.1,d.progressiveRealExtension hT (stoppedIntegrand (U k) τ) r u)=_
    rw [d.stoppedIntegrand_primitive_prefix hT (U k) τ s u]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    dsimp only [progressiveRealExtension,U]
    rw [scalarTimeClamp_value d.T hT r ⟨hr.1.le,hr.2.trans (min s (τ u)).2.2⟩]
  have hZ (k:Fin 2) (s:Icc (0:ℝ) d.T) : M k s u+A k s u=
      planarPathCoordinate k (u (min s (τ u)))-planarPathCoordinate k (u ⟨0,le_rfl,hT⟩) := by
    dsimp only [M]
    rw [he,hA]
    dsimp only [PlanarCoefficientField.pathCompensated]
    ring
  have hI : (∫r in Ioc 0 t.1,
      (d.progressiveRealExtension hT (M i) r u+d.progressiveRealExtension hT (A i) r u)*
        d.progressiveRealExtension hT (D j) r u+
      (d.progressiveRealExtension hT (M j) r u+d.progressiveRealExtension hT (A j) r u)*
        d.progressiveRealExtension hT (D i) r u+d.progressiveRealExtension hT Q r u)=
      ∫r in Ioc 0 (min t (τ u)).1,d.progressiveRealExtension hT Z r u := by
    calc
      _ = ∫r in Ioc 0 t.1,d.progressiveRealExtension hT (stoppedIntegrand Z τ) r u := by
        apply integral_congr_ae
        apply ae_of_all
        intro r
        let s:=scalarTimeClamp d.T hT r
        change (M i s u+A i s u)*D j s u+(M j s u+A j s u)*D i s u+Q s u=
          stoppedIntegrand Z τ s u
        by_cases hs:s≤τ u
        · rw [hZ,hZ]
          simp only [D,Q,stoppedIntegrand,hs,ite_true,min_eq_left hs,U,q,Z]
        · simp only [D,Q,stoppedIntegrand,hs,ite_false,mul_zero,add_zero]
      _ = _ := d.stoppedIntegrand_primitive_prefix hT Z τ t u
  rw [c.pathCenteredProductGeneratorCompensated_eq d.T hT i j u (min t (τ u)) hbi hbj hcov]
  change (M i t u+A i t u)*(M j t u+A j t u)-
    (∫r in Ioc 0 t.1,
      (d.progressiveRealExtension hT (M i) r u+d.progressiveRealExtension hT (A i) r u)*d.progressiveRealExtension hT (D j) r u+
      (d.progressiveRealExtension hT (M j) r u+d.progressiveRealExtension hT (A j) r u)*d.progressiveRealExtension hT (D i) r u+
      d.progressiveRealExtension hT Q r u)=_
  rw [hZ,hZ,hI]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  dsimp only [progressiveRealExtension,Z]
  rw [scalarTimeClamp_value d.T hT r ⟨hr.1.le,hr.2.trans (min t (τ u)).2.2⟩]

end OriginalLSVCoefficientValues
end
end LSV
