import LSV.Classical.CenteredFieldTransfer
import LSV.Classical.OriginalWholeSpaceCalibratedFlux

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

theorem centeredSpaceTimeField_congr_ae (κ : Measure ℝ) [SFinite κ] (Lx Ly : ℝ)
    (f g : ℝ×(ℝ×ℝ)→ℝ) (he : f=ᵐ[κ.prod (rectangleMeasure Lx Ly)]g) :
    centeredSpaceTimeField Lx Ly f=ᵐ[κ.prod (volume : Measure (ℝ×ℝ))]
      centeredSpaceTimeField Lx Ly g := by
  have h1 : ∀ᵐ w ∂κ.prod (rectangleMeasure Lx Ly),0≤f w-g w:=he.mono (fun w hw=>by simp [hw])
  have h2 : ∀ᵐ w ∂κ.prod (rectangleMeasure Lx Ly),0≤g w-f w:=he.mono (fun w hw=>by simp [hw])
  filter_upwards [centeredSpaceTimeField_nonnegative κ Lx Ly (fun w=>f w-g w) h1,
    centeredSpaceTimeField_nonnegative κ Lx Ly (fun w=>g w-f w) h2] with w hfw hgw
  dsimp only [centeredSpaceTimeField] at hfw hgw ⊢
  by_cases hw : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hw] at hfw hgw ⊢
    linarith
  · simp only [indicator_of_notMem hw]

/-- Multipliers are translated, while only the density is zero extended. -/
theorem centeredSpaceTimeField_mul (Lx Ly : ℝ) (V p : ℝ×(ℝ×ℝ)→ℝ)
    (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly (fun u=>V u*p u) w=
      V (w.1,w.2+(Lx/2,Ly/2))*centeredSpaceTimeField Lx Ly p w := by
  dsimp only [centeredSpaceTimeField]
  by_cases hw : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · simp only [indicator_of_mem hw]
  · simp only [indicator_of_notMem hw,mul_zero]

/-- Exact factor integration through translation and zero extension. This
identity uses total Bochner integrals and therefore also treats bad fibres. -/
theorem centeredSpaceTimeField_factorIntegral (Lx Ly : ℝ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (t x : ℝ) (hx : x+Lx/2∈Icc 0 Lx) :
    (∫ y,centeredSpaceTimeField Lx Ly p (t,(x,y)) ∂volume)=
      ∫ y in Icc 0 Ly,p (t,(x+Lx/2,y)) ∂volume := by
  have he : (fun y=>centeredSpaceTimeField Lx Ly p (t,(x,y)))=
      (fun y=>(Icc 0 Ly).indicator (fun z=>p (t,(x+Lx/2,z))) (y+Ly/2)):=by
    funext y
    change (Icc 0 Lx ×ˢ Icc 0 Ly).indicator (fun z=>p (t,z)) (x+Lx/2,y+Ly/2)=_
    by_cases hy : y+Ly/2∈Icc 0 Ly
    · simp only [indicator_of_mem (show (x+Lx/2,y+Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly from ⟨hx,hy⟩),indicator_of_mem hy]
    · simp only [indicator_of_notMem (show (x+Lx/2,y+Ly/2)∉Icc 0 Lx ×ˢ Icc 0 Ly from fun h=>hy h.2),indicator_of_notMem hy]
  rw [he,integral_add_right_eq_self,integral_indicator measurableSet_Icc]

/-- Recomputing the quotient from centred densities agrees exactly with
centering the quotient computed from the original rectangular fibres.
Outside the cell both sides vanish, including 0/0 cases. -/
theorem centeredSpaceTimeField_calibratedFlux (Lx Ly : ℝ)
    (p V : ℝ×(ℝ×ℝ)→ℝ) (w : ℝ×(ℝ×ℝ)) :
    centeredSpaceTimeField Lx Ly
      (fun u=>V u*p u/((∫ y in Icc 0 Ly,V (u.1,(u.2.1,y))*p (u.1,(u.2.1,y)) ∂volume)/
        (∫ y in Icc 0 Ly,p (u.1,(u.2.1,y)) ∂volume))) w=
    wholeSpaceCalibratedFlux (centeredSpaceTimeField Lx Ly p)
      (fun u=>V (u.1,u.2+(Lx/2,Ly/2))) w := by
  have hprod : (fun u=>V (u.1,u.2+(Lx/2,Ly/2))*centeredSpaceTimeField Lx Ly p u)=
      centeredSpaceTimeField Lx Ly (fun u=>V u*p u):=
    funext (fun u=>(centeredSpaceTimeField_mul Lx Ly V p u).symm)
  unfold wholeSpaceCalibratedFlux wholeSpaceFactorIntegral
  rw [hprod]
  by_cases hw : w.2+(Lx/2,Ly/2)∈Icc 0 Lx ×ˢ Icc 0 Ly
  · rw [centeredSpaceTimeField_factorIntegral Lx Ly _ w.1 w.2.1 hw.1,
      centeredSpaceTimeField_factorIntegral Lx Ly _ w.1 w.2.1 hw.1]
    dsimp only [centeredSpaceTimeField]
    rw [indicator_of_mem hw,indicator_of_mem hw]
    rfl
  · dsimp only [centeredSpaceTimeField]
    rw [indicator_of_notMem hw,indicator_of_notMem hw,mul_zero,zero_div]

end
end LSV
