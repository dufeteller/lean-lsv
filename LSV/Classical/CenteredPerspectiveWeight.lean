import LSV.Classical.CenteredFluxAlgebra
import LSV.Classical.OriginalWholeSpacePriceWeight

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def rectanglePerspectiveWeight (Ly : ℝ) (p V : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ((∫ y in Icc 0 Ly,V (w.1,(w.2.1,y))*p (w.1,(w.2.1,y)) ∂volume)/
    (∫ y in Icc 0 Ly,p (w.1,(w.2.1,y)) ∂volume))^2*
  ((∫ y in Icc 0 Ly,(V (w.1,(w.2.1,y)))⁻¹*p (w.1,(w.2.1,y)) ∂volume)/
    (∫ y in Icc 0 Ly,p (w.1,(w.2.1,y)) ∂volume))/V w

/-- Exact centering of every perspective-weight moment. This includes
the exterior zero-density region and requires no regularity or positivity
premise because the fibre integrals are the literal total integrals. -/
theorem centeredSpaceTimeField_perspectiveWeight_transform
    (Lx Ly : ℝ) (p V : ℝ×(ℝ×ℝ)→ℝ) (f : ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly
      (fun u=>f (rectanglePerspectiveWeight Ly p V u)*p u) w=
      f (wholeSpacePerspectiveWeight (centeredSpaceTimeField Lx Ly p)
        (fun u=>V (u.1,u.2+(Lx/2,Ly/2))) w)*
          centeredSpaceTimeField Lx Ly p w := by
  have hprod : (fun u=>V (u.1,u.2+(Lx/2,Ly/2))*centeredSpaceTimeField Lx Ly p u)=
      centeredSpaceTimeField Lx Ly (fun u=>V u*p u):=
    funext (fun u=>(centeredSpaceTimeField_mul Lx Ly V p u).symm)
  have hinv : (fun u=>(V (u.1,u.2+(Lx/2,Ly/2)))⁻¹*centeredSpaceTimeField Lx Ly p u)=
      centeredSpaceTimeField Lx Ly (fun u=>(V u)⁻¹*p u):=
    funext (fun u=>(centeredSpaceTimeField_mul Lx Ly (fun z=>(V z)⁻¹) p u).symm)
  by_cases hw : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · have hq:=centeredSpaceTimeField_factorIntegral Lx Ly p w.1 w.2.1 hw.1
    have hA:=centeredSpaceTimeField_factorIntegral Lx Ly (fun u=>V u*p u) w.1 w.2.1 hw.1
    have hB:=centeredSpaceTimeField_factorIntegral Lx Ly (fun u=>(V u)⁻¹*p u) w.1 w.2.1 hw.1
    have hid : wholeSpacePerspectiveWeight (centeredSpaceTimeField Lx Ly p)
        (fun u=>V (u.1,u.2+(Lx/2,Ly/2))) w=
          rectanglePerspectiveWeight Ly p V (w.1,w.2+(Lx/2,Ly/2)) := by
      unfold wholeSpacePerspectiveWeight Calibration.perspectiveWeight rectanglePerspectiveWeight
      dsimp only
      have hAy : (fun y=>V (w.1,(w.2.1,y)+(Lx/2,Ly/2))*
          centeredSpaceTimeField Lx Ly p (w.1,(w.2.1,y)))=
          (fun y=>centeredSpaceTimeField Lx Ly (fun u=>V u*p u) (w.1,(w.2.1,y))) := by
        funext y; exact congrFun hprod (w.1,(w.2.1,y))
      have hBy : (fun y=>(V (w.1,(w.2.1,y)+(Lx/2,Ly/2)))⁻¹*
          centeredSpaceTimeField Lx Ly p (w.1,(w.2.1,y)))=
          (fun y=>centeredSpaceTimeField Lx Ly (fun u=>(V u)⁻¹*p u) (w.1,(w.2.1,y))) := by
        funext y; exact congrFun hinv (w.1,(w.2.1,y))
      rw [hAy,hBy,hq,hA,hB]
      rfl
    rw [hid]
    dsimp only [centeredSpaceTimeField]
    rw [indicator_of_mem hw,indicator_of_mem hw]
  · have hz : centeredSpaceTimeField Lx Ly p w=0 := by
      exact indicator_of_notMem hw _
    rw [hz,mul_zero]
    exact indicator_of_notMem hw _

/-- Every real moment transfers exactly, including at the exterior zero set. -/
theorem centeredSpaceTimeField_perspectiveWeight_moment
    (Lx Ly : ℝ) (p V : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly
      (fun u=>|rectanglePerspectiveWeight Ly p V u|^r*p u) w=
      |wholeSpacePerspectiveWeight (centeredSpaceTimeField Lx Ly p)
        (fun u=>V (u.1,u.2+(Lx/2,Ly/2))) w|^r*
          centeredSpaceTimeField Lx Ly p w :=
  centeredSpaceTimeField_perspectiveWeight_transform Lx Ly p V (fun z=>|z|^r) w

end
end LSV
