import LSV.ScalarDrivenEulerMeasurable

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- Finite Euler iterates only depend on the values of their input. This
comparison allows the two inputs to live on different spaces. -/
theorem scalarDrivenEulerProcess_congr_input (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω Ω' : Type*} (n : ℕ) (ξ : Ω → ℝ) (ξ' : Ω' → ℝ)
    (W : Icc (0:ℝ) d.T → Ω → ℝ) (W' : Icc (0:ℝ) d.T → Ω' → ℝ)
    (ω : Ω) (ω' : Ω') (hξ : ξ ω=ξ' ω') (hW : ∀ s,W s ω=W' s ω')
    (t : Icc (0:ℝ) d.T) :
    d.scalarDrivenEulerProcess hT n ξ W t ω=d.scalarDrivenEulerProcess hT n ξ' W' t ω' := by
  have hs (k) : d.scalarDrivenEulerState hT n ξ W k ω=d.scalarDrivenEulerState hT n ξ' W' k ω' := by
    induction k with
    | zero => exact hξ
    | succ k ih => simp only [scalarDrivenEulerState,ih,hW]
  simp only [scalarDrivenEulerProcess,elementaryMartingaleProcess,elementaryMartingaleSegment,
    scalarDrivenEulerVariance,scalarDrivenEulerDiffusion,hs,hW,hξ]

/-- Evaluation of the Borel Euler path map is the actual driven process. -/
theorem scalarDrivenEulerPath_apply_input (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    {Ω : Type*} (n : ℕ) (ξ : Ω → ℝ) (W : Icc (0:ℝ) d.T → Ω → ℝ)
    (B : Ω → C(Icc (0:ℝ) d.T,ℝ)) (ω : Ω) (hB : ∀ s,B ω s=W s ω)
    (t : Icc (0:ℝ) d.T) :
    d.scalarDrivenEulerPath hT n (ξ ω,B ω) t=d.scalarDrivenEulerProcess hT n ξ W t ω :=
  d.scalarDrivenEulerProcess_congr_input hT n (fun _ : Unit => ξ ω) ξ
    (fun s (_ : Unit) => B ω s) W () ω rfl hB t

/-- Stopping the driving path at the observation time does not change
the corresponding Euler value. This is pointwise nonanticipation. -/
theorem scalarDrivenEulerPath_stop (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (n : ℕ) (t : Icc (0:ℝ) d.T) (p : ℝ × C(Icc (0:ℝ) d.T,ℝ)) :
    d.scalarDrivenEulerPath hT.le n (p.1,scalarStoppedPath t p.2) t=
      d.scalarDrivenEulerPath hT.le n p t := by
  have he (u : ℝ × C(Icc (0:ℝ) d.T,ℝ)) :
      d.scalarDrivenEulerPath hT.le n u t=
        d.scalarDrivenEulerProcess hT.le n Prod.fst
          (fun s (q : ℝ × C(Icc (0:ℝ) d.T,ℝ)) => q.2 s) t u :=
    d.scalarDrivenEulerPath_apply_input hT.le n Prod.fst _ Prod.snd u (fun _ => rfl) t
  rw [he,he]
  apply d.scalarDrivenEulerProcess_past hT n Prod.fst
    (fun s (q : ℝ × C(Icc (0:ℝ) d.T,ℝ)) => q.2 s) t
    (p.1,scalarStoppedPath t p.2) p rfl
  intro s hs
  simp only [scalarStoppedPath_apply,min_eq_left hs]

end OriginalLSVCoefficientValues
end
end LSV
