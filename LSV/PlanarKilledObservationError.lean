import LSV.StoppedDriftResidual
import LSV.PlanarPathCoefficientL1Budget

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace LSV
noncomputable section

/-- An L1 occupation budget controls every stopped time primitive in L1
under the same path law. The coefficient may be unbounded. -/
theorem planarKilledPrimitive_L1_bound (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℝ)
    (F:ℝ×(ℝ×ℝ)→ℝ) (hF:Measurable F)
    (hi:Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (t:Icc (0:ℝ) T) :
    Integrable (fun u=>planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
    (∫u,|planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u|
      ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
        ∫w,|F w| ∂planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩ := by
  let E := fun w=>|F w|
  have hEm : Measurable E := continuous_abs.measurable.comp hF
  have hEE := planarKilledOccupation_integrable_primitive T hT P R ⟨T,hT,le_rfl⟩ E hEm hi.abs
  have hterminal (u:C(Icc (0:ℝ) T,ℝ×ℝ)) :
      planarPathCoefficientIntegral E T hT (min (⟨T,hT,le_rfl⟩:Icc (0:ℝ) T)
        (planarPathExit T hT R u)) u=
      planarPathCoefficientIntegral E T hT (planarPathExit T hT R u) u :=
    congrArg (fun r:ℝ=>planarPathCoefficientIntegral E T hT r u)
      (min_eq_right (planarPathExit T hT R u).2.2)
  have hET : Integrable (fun u=>planarPathCoefficientIntegral E T hT (planarPathExit T hT R u) u)
      (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
    exact hEE.1.congr (ae_of_all _ hterminal)
  have hbound : ∀ᵐu∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)),
      |planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u|≤
        planarPathCoefficientIntegral E T hT (planarPathExit T hT R u) u := by
    filter_upwards [planarKilledPrimitive_increment_le T hT P R F E hF hEm 0 le_rfl
      (fun _=>abs_nonneg _) (fun w=>by simp [E]) hi.abs] with u hu
    simpa [planarPathCoefficientIntegral] using hu ⟨0,⟨le_rfl,hT⟩⟩ t t.2.1
  have hFi : Integrable (fun u=>planarPathCoefficientIntegral F T hT
      (min t (planarPathExit T hT R u)) u) (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) :=
    hET.mono' (planarKilledPrimitive_measurable T hT R F hF t).aestronglyMeasurable hbound
  refine ⟨hFi,(integral_mono_ae hFi.abs hET hbound).trans_eq ?_⟩
  exact (integral_congr_ae (ae_of_all _ (fun u=>(hterminal u).symm))).trans hEE.2.symm

/-- Multiplication by any bounded path observation preserves the killed
occupation error estimate. The same full-measure event gives subtraction
at every time. -/
theorem planarKilledPrimitive_observation_error (T:ℝ) (hT:0≤T)
    (P:ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R:ℝ)
    (F G:ℝ×(ℝ×ℝ)→ℝ) (hF:Measurable F) (hG:Measurable G)
    (hiF:Integrable F (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (hiG:Integrable G (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩))
    (B:C(Icc (0:ℝ) T,ℝ×ℝ)→ᵇℝ) (t:Icc (0:ℝ) T) :
    |∫u,B u*(planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u-
      planarPathCoefficientIntegral G T hT (min t (planarPathExit T hT R u)) u)
      ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))|≤
      ‖B‖*(∫w,|F w-G w| ∂planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩) := by
  have hD := planarKilledPrimitive_L1_bound T hT P R (fun w=>F w-G w)
    (hF.sub hG) (hiF.sub hiG) t
  have he : (fun u=>B u*(planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R u)) u-
      planarPathCoefficientIntegral G T hT (min t (planarPathExit T hT R u)) u))=ᵐ[(P:Measure _)]
      (fun u=>B u*planarPathCoefficientIntegral (fun w=>F w-G w) T hT
        (min t (planarPathExit T hT R u)) u) :=
    (planarKilledPrimitive_sub_ae T hT P R F G hF hG hiF hiG).mono
      (fun u hu=>congrArg (fun r:ℝ=>B u*r) (hu t).symm)
  rw [integral_congr_ae he]
  calc
    _ ≤ ∫u,|B u*planarPathCoefficientIntegral (fun w=>F w-G w) T hT
        (min t (planarPathExit T hT R u)) u| ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := abs_integral_le_integral_abs
    _ ≤ ∫u,‖B‖*|planarPathCoefficientIntegral (fun w=>F w-G w) T hT
        (min t (planarPathExit T hT R u)) u| ∂(P:Measure C(Icc (0:ℝ) T,ℝ×ℝ)) := by
      apply integral_mono (hD.1.bdd_mul B.continuous.measurable.aestronglyMeasurable
        (ae_of_all _ B.norm_coe_le_norm)).abs (hD.1.abs.const_mul ‖B‖)
      intro u
      change |B u*planarPathCoefficientIntegral (fun w=>F w-G w) T hT
        (min t (planarPathExit T hT R u)) u|≤_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (B.norm_coe_le_norm u) (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hD.2 (norm_nonneg _)

end
end LSV
