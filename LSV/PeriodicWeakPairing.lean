import LSV.FiniteWeakResidual

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Actual rectangular integration as a linear functional on continuous
lifts. This packages all compact-domain integrability obligations. -/
def rectFunctional (Lx Ly : ℝ) : C(ℝ × ℝ, ℝ) →ₗ[ℝ] ℝ where
  toFun F := rectIntegral Lx Ly (fun x y => F (x,y))
  map_add' F G := rectIntegral_add Lx Ly _ _ F.continuous G.continuous
  map_smul' c F := rectIntegral_const_mul Lx Ly c _

theorem smooth_rect_ibp_x (Lx Ly : ℝ) (hLx : 0 < Lx)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : PeriodicXY F Lx Ly) (hpG : PeriodicXY G Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*partialX G (x,y)) =
      -rectIntegral Lx Ly (fun x y => partialX F (x,y)*G (x,y)) :=
  rectangle_ibp_x _ _ _ _ Lx Ly hLx.le hF.continuous
    (smooth_partialX _ hF).continuous hG.continuous (smooth_partialX _ hG).continuous
    hpF.1 hpG.1 (smooth_slice_derivative_x _ hF) (smooth_slice_derivative_x _ hG)

theorem smooth_rect_ibp_y (Lx Ly : ℝ) (hLy : 0 < Ly)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : PeriodicXY F Lx Ly) (hpG : PeriodicXY G Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*partialY G (x,y)) =
      -rectIntegral Lx Ly (fun x y => partialY F (x,y)*G (x,y)) :=
  rectangle_ibp_y _ _ _ _ Lx Ly hLy.le
    (smooth_partialY _ hF).continuous (smooth_partialY _ hG).continuous hpF.2 hpG.2
    (smooth_slice_derivative_y _ hF) (smooth_slice_derivative_y _ hG)

theorem smooth_rect_ibp_xx (Lx Ly : ℝ) (hLx : 0 < Lx)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : PeriodicXY F Lx Ly) (hpG : PeriodicXY G Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*partialX (partialX G) (x,y)) =
      rectIntegral Lx Ly (fun x y => partialX (partialX F) (x,y)*G (x,y)) := by
  rw [smooth_rect_ibp_x Lx Ly hLx F (partialX G) hF (smooth_partialX _ hG) hpF
    (periodicXY_partialX _ _ _ hG hpG),
    smooth_rect_ibp_x Lx Ly hLx (partialX F) G (smooth_partialX _ hF) hG
      (periodicXY_partialX _ _ _ hF hpF) hpG,neg_neg]

theorem smooth_rect_ibp_yy (Lx Ly : ℝ) (hLy : 0 < Ly)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : PeriodicXY F Lx Ly) (hpG : PeriodicXY G Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*partialY (partialY G) (x,y)) =
      rectIntegral Lx Ly (fun x y => partialY (partialY F) (x,y)*G (x,y)) := by
  rw [smooth_rect_ibp_y Lx Ly hLy F (partialY G) hF (smooth_partialY _ hG) hpF
    (periodicXY_partialY _ _ _ hG hpG),
    smooth_rect_ibp_y Lx Ly hLy (partialY F) G (smooth_partialY _ hF) hG
      (periodicXY_partialY _ _ _ hF hpF) hpG,neg_neg]

theorem smooth_rect_ibp_xy (Lx Ly : ℝ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (hpF : PeriodicXY F Lx Ly) (hpG : PeriodicXY G Lx Ly) :
    rectIntegral Lx Ly (fun x y => F (x,y)*partialX (partialY G) (x,y)) =
      rectIntegral Lx Ly (fun x y => partialY (partialX F) (x,y)*G (x,y)) := by
  rw [smooth_rect_ibp_x Lx Ly hLx F (partialY G) hF (smooth_partialY _ hG) hpF
    (periodicXY_partialY _ _ _ hG hpG),
    smooth_rect_ibp_y Lx Ly hLy (partialX F) G (smooth_partialX _ hF) hG
      (periodicXY_partialX _ _ _ hF hpF) hpG,neg_neg]

namespace TorusLSVData

/-- Full weak generator pairing from two genuine integrations by parts,
including the sign of the price drift and the actual mixed flux. -/
theorem operator_test_pairing (d : TorusLSVData) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ d.Lx d.Ly) :
    rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y)) =
    rectIntegral d.Lx d.Ly (fun x y =>
      (partialX (partialX φ) (x,y)-partialX φ (x,y))/2*d.P (x,y)+
      partialY (partialX φ) (x,y)*d.C0 (x,y)+
      partialY (partialY φ) (x,y)/2*d.H (x,y)+partialY φ (x,y)*d.J (x,y)) := by
  let I := rectFunctional d.Lx d.Ly
  let f : C(ℝ × ℝ,ℝ) := ⟨φ,hφ.continuous⟩
  let fx : C(ℝ × ℝ,ℝ) := ⟨partialX φ,(smooth_partialX _ hφ).continuous⟩
  let fxx : C(ℝ × ℝ,ℝ) := ⟨partialX (partialX φ),(smooth_partialX _ (smooth_partialX _ hφ)).continuous⟩
  let fy : C(ℝ × ℝ,ℝ) := ⟨partialY φ,(smooth_partialY _ hφ).continuous⟩
  let fyy : C(ℝ × ℝ,ℝ) := ⟨partialY (partialY φ),(smooth_partialY _ (smooth_partialY _ hφ)).continuous⟩
  let fyx : C(ℝ × ℝ,ℝ) := ⟨partialY (partialX φ),(smooth_partialY _ (smooth_partialX _ hφ)).continuous⟩
  let P : C(ℝ × ℝ,ℝ) := ⟨d.P,d.smooth_P.continuous⟩
  let Px : C(ℝ × ℝ,ℝ) := ⟨partialX d.P,(smooth_partialX _ d.smooth_P).continuous⟩
  let Pxx : C(ℝ × ℝ,ℝ) := ⟨partialX (partialX d.P),(smooth_partialX _ (smooth_partialX _ d.smooth_P)).continuous⟩
  let C : C(ℝ × ℝ,ℝ) := ⟨d.C0,d.smooth_C0.continuous⟩
  let Cxy : C(ℝ × ℝ,ℝ) := ⟨partialX (partialY d.C0),(smooth_partialX _ (smooth_partialY _ d.smooth_C0)).continuous⟩
  let H : C(ℝ × ℝ,ℝ) := ⟨d.H,d.smooth_H.continuous⟩
  let Hyy : C(ℝ × ℝ,ℝ) := ⟨partialY (partialY d.H),(smooth_partialY _ (smooth_partialY _ d.smooth_H)).continuous⟩
  let J : C(ℝ × ℝ,ℝ) := ⟨d.J,d.smooth_J.continuous⟩
  let Jy : C(ℝ × ℝ,ℝ) := ⟨partialY d.J,(smooth_partialY _ d.smooth_J).continuous⟩
  have hxx : I (f*Pxx)=I (fxx*P) :=
    smooth_rect_ibp_xx d.Lx d.Ly d.hLx φ d.P hφ d.smooth_P hpφ d.per_P
  have hx : I (f*Px)= -I (fx*P) :=
    smooth_rect_ibp_x d.Lx d.Ly d.hLx φ d.P hφ d.smooth_P hpφ d.per_P
  have hxy : I (f*Cxy)=I (fyx*C) :=
    smooth_rect_ibp_xy d.Lx d.Ly d.hLx d.hLy φ d.C0 hφ d.smooth_C0 hpφ d.per_C0
  have hyy : I (f*Hyy)=I (fyy*H) :=
    smooth_rect_ibp_yy d.Lx d.Ly d.hLy φ d.H hφ d.smooth_H hpφ d.per_H
  have hy : I (f*Jy)= -I (fy*J) :=
    smooth_rect_ibp_y d.Lx d.Ly d.hLy φ d.J hφ d.smooth_J hpφ d.per_J
  have hleft : rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y)) =
      I (((1/2 : ℝ) • (f*Pxx+f*Px)+f*Cxy)+(1/2 : ℝ) • (f*Hyy)-f*Jy) := by
    congr 1
    funext x y
    change φ (x,y)*d.operator (x,y) = (1/2)*(φ (x,y)*partialX (partialX d.P) (x,y)+φ (x,y)*partialX d.P (x,y))+
      φ (x,y)*partialX (partialY d.C0) (x,y)+(1/2)*(φ (x,y)*partialY (partialY d.H) (x,y))-φ (x,y)*partialY d.J (x,y)
    rw [d.operator_fokker_planck]
    ring
  have hright : rectIntegral d.Lx d.Ly (fun x y =>
      (partialX (partialX φ) (x,y)-partialX φ (x,y))/2*d.P (x,y)+
      partialY (partialX φ) (x,y)*d.C0 (x,y)+
      partialY (partialY φ) (x,y)/2*d.H (x,y)+partialY φ (x,y)*d.J (x,y)) =
      I (((1/2 : ℝ) • (fxx*P-fx*P)+fyx*C)+(1/2 : ℝ) • (fyy*H)+fy*J) := by
    congr 1
    funext x y
    change _ = (1/2)*(partialX (partialX φ) (x,y)*d.P (x,y)-partialX φ (x,y)*d.P (x,y))+
      partialY (partialX φ) (x,y)*d.C0 (x,y)+(1/2)*(partialY (partialY φ) (x,y)*d.H (x,y))+
      partialY φ (x,y)*d.J (x,y)
    ring
  rw [hleft,hright]
  simp only [map_add,map_sub,map_smul,smul_eq_mul,hxx,hx,hxy,hyy,hy]
  ring
end TorusLSVData
end
end LSV
