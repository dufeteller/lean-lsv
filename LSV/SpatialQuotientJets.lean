import LSV.SpatialGaussianQuotientC2Bounds
import LSV.SpatialAdjointJetExpansion

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

def scalarQuotientFirstJet (n nu d du : ℝ) : ℝ := (nu*d-n*du)/(d*d)
def scalarQuotientSecondJet (n nu nv nuv d du dv duv : ℝ) : ℝ :=
  (nuv-scalarQuotientFirstJet n nu d du*dv-scalarQuotientFirstJet n nv d dv*du-(n/d)*duv)/d

/-- Six rational expressions involving only the six actual numerator and
denominator jets. This definition makes no differentiability assertion. -/
def spatialQuotientJet (N D : Fin 6→ℝ) : Fin 6→ℝ :=
  ![N 0/D 0,scalarQuotientFirstJet (N 0) (N 1) (D 0) (D 1),
    scalarQuotientFirstJet (N 0) (N 2) (D 0) (D 2),
    scalarQuotientSecondJet (N 0) (N 1) (N 1) (N 3) (D 0) (D 1) (D 1) (D 3),
    scalarQuotientSecondJet (N 0) (N 1) (N 2) (N 4) (D 0) (D 1) (D 2) (D 4),
    scalarQuotientSecondJet (N 0) (N 2) (N 2) (N 5) (D 0) (D 2) (D 2) (D 5)]

/-- Actual second directional quotient rule, derived from the genuine
second product rule and the identity (f/g)g=f. -/
theorem spatialDirectionalPartial_quotient_twice (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgn : ∀z,g z≠0)
    (u v z : ℝ×ℝ) :
    spatialDirectionalPartial v (spatialDirectionalPartial u (fun y=>f y/g y)) z=
      scalarQuotientSecondJet (f z) (spatialDirectionalPartial u f z)
        (spatialDirectionalPartial v f z) (spatialDirectionalPartial v (spatialDirectionalPartial u f) z)
        (g z) (spatialDirectionalPartial u g z) (spatialDirectionalPartial v g z)
        (spatialDirectionalPartial v (spatialDirectionalPartial u g) z) := by
  let p:=fun y=>f y/g y
  have hp : ContDiff ℝ 2 p:=hf.div hg hgn
  have he : (fun y=>p y*g y)=f:=by
    funext y
    exact div_mul_cancel₀ _ (hgn y)
  have hh:=congrFun (spatialDirectionalPartial_twice_mul u v p g hp hg) z
  rw [he] at hh
  have hu:=congrFun (spatial_directional_quotient_eq f g
    (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) hgn u) z
  have hv:=congrFun (spatial_directional_quotient_eq f g
    (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) hgn v) z
  change spatialDirectionalPartial u p z=scalarQuotientFirstJet (f z)
    (spatialDirectionalPartial u f z) (g z) (spatialDirectionalPartial u g z) at hu
  change spatialDirectionalPartial v p z=scalarQuotientFirstJet (f z)
    (spatialDirectionalPartial v f z) (g z) (spatialDirectionalPartial v g z) at hv
  rw [hu,hv] at hh
  unfold scalarQuotientSecondJet
  apply (eq_div_iff (hgn z)).2
  change spatialDirectionalPartial v (spatialDirectionalPartial u p) z*g z=_
  change spatialDirectionalPartial v (spatialDirectionalPartial u f) z=
    spatialDirectionalPartial v (spatialDirectionalPartial u p) z*g z+
      scalarQuotientFirstJet (f z) (spatialDirectionalPartial u f z) (g z) (spatialDirectionalPartial u g z)*
        spatialDirectionalPartial v g z+
      scalarQuotientFirstJet (f z) (spatialDirectionalPartial v f z) (g z) (spatialDirectionalPartial v g z)*
        spatialDirectionalPartial u g z+(f z/g z)*spatialDirectionalPartial v (spatialDirectionalPartial u g) z at hh
  linarith only [hh]

/-- All six rational expressions are the actual jets of the quotient. -/
theorem spatialTestJet_quotient (f g : ℝ×ℝ→ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (hgn : ∀z,g z≠0)
    (i : Fin 6) (z : ℝ×ℝ) :
    spatialTestJet (fun y=>f y/g y) i z=
      spatialQuotientJet (fun j=>spatialTestJet f j z) (fun j=>spatialTestJet g j z) i := by
  fin_cases i
  · rfl
  · exact congrFun (spatial_directional_quotient_eq f g
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) hgn (1,0)) z
  · exact congrFun (spatial_directional_quotient_eq f g
      (hf.differentiable (by norm_num)) (hg.differentiable (by norm_num)) hgn (0,1)) z
  · exact spatialDirectionalPartial_quotient_twice f g hf hg hgn (1,0) (1,0) z
  · exact spatialDirectionalPartial_quotient_twice f g hf hg hgn (1,0) (0,1) z
  · exact spatialDirectionalPartial_quotient_twice f g hf hg hgn (0,1) (0,1) z

theorem spatialQuotientJet_measurable {X : Type*} [MeasurableSpace X]
    (N D : Fin 6→X→ℝ) (hN : ∀i,Measurable (N i)) (hD : ∀i,Measurable (D i)) (i : Fin 6) :
    Measurable (fun w=>spatialQuotientJet (fun j=>N j w) (fun j=>D j w) i) := by
  have hfirst (j : Fin 6) : Measurable (fun w=>scalarQuotientFirstJet (N 0 w) (N j w) (D 0 w) (D j w)) := by
    unfold scalarQuotientFirstJet
    fun_prop
  have hsecond (j k l : Fin 6) : Measurable
      (fun w=>scalarQuotientSecondJet (N 0 w) (N j w) (N k w) (N l w)
        (D 0 w) (D j w) (D k w) (D l w)) := by
    unfold scalarQuotientSecondJet
    fun_prop
  fin_cases i
  · exact (hN 0).div (hD 0)
  · exact hfirst 1
  · exact hfirst 2
  · exact hsecond 1 1 3
  · exact hsecond 1 2 4
  · exact hsecond 2 2 5

end
end LSV
