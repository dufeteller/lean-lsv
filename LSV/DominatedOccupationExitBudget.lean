import LSV.SpatialExitCutoff
import LSV.PeriodicTestSmoothing

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- A general two-dimensional diffusion generator, with coefficients
ordered b_x,b_y,A_xx/2,A_xy,A_yy/2. -/
def spatialLinearGenerator (c : Fin 5→ℝ×(ℝ×ℝ)→ℝ)
    (φ : ℝ×ℝ→ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑i : Fin 5,spatialDifferentialJet φ i w.2*c i w

/-- Integrable occupation coefficients suffice to control the generator
of an explicit exit cutoff. The killed occupation may be any measure below
the reference occupation; no bounded coefficient or position moment occurs. -/
theorem dominated_occupation_cutoff_generator_bound
    (μ ν : Measure (ℝ×(ℝ×ℝ))) (hν : ν≤μ)
    (c : Fin 5→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Integrable (c i) μ)
    (B : ℝ) (hB : 0≤B)
    (hb : ∀m i z,|spatialDifferentialJet (spatialSmoothCutoff m) i z|≤B/((m:ℝ)+1))
    (m : ℕ) :
    Integrable (spatialLinearGenerator c (spatialSmoothCutoff m)) ν ∧
    |∫w,spatialLinearGenerator c (spatialSmoothCutoff m) w ∂ν|≤
      B/((m:ℝ)+1)*(∑i : Fin 5,∫w,|c i w| ∂μ) := by
  have hRn:0≤B/((m:ℝ)+1):=div_nonneg hB (by positivity)
  have hi (i : Fin 5):Integrable (fun w=>spatialDifferentialJet (spatialSmoothCutoff m) i w.2*c i w) ν:=by
    apply ((hc i).mono_measure hν).bdd_mul
      (((spatialTestJet_smooth _ (spatialSmoothCutoff_smooth m) i.succ).continuous.comp continuous_snd).aestronglyMeasurable)
    exact ae_of_all _ (fun w=>by simpa only [Real.norm_eq_abs, spatialDifferentialJet, Function.comp_apply] using hb m i w.2)
  have hsum:Integrable (spatialLinearGenerator c (spatialSmoothCutoff m)) ν:=
    integrable_finsetSum Finset.univ (fun i _=>hi i)
  have habs:Integrable (fun w=>∑i : Fin 5,|c i w|) μ:=
    integrable_finsetSum Finset.univ (fun i _=>(hc i).abs)
  have hiν:Integrable (fun w=>B/((m:ℝ)+1)*(∑i : Fin 5,|c i w|)) ν:=
    (habs.mono_measure hν).const_mul _
  have hpt (w : ℝ×(ℝ×ℝ)):
      |spatialLinearGenerator c (spatialSmoothCutoff m) w|≤B/((m:ℝ)+1)*(∑i : Fin 5,|c i w|):=by
    calc
      _≤∑i : Fin 5,|spatialDifferentialJet (spatialSmoothCutoff m) i w.2*c i w|:=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑i : Fin 5,B/((m:ℝ)+1)*|c i w|:=by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hb m i w.2) (abs_nonneg _)
      _=_:=by rw [Finset.mul_sum]
  refine ⟨hsum,?_⟩
  calc
    _≤∫w,|spatialLinearGenerator c (spatialSmoothCutoff m) w| ∂ν:=
      by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := ν)
            (fun w=>spatialLinearGenerator c (spatialSmoothCutoff m) w)
    _≤∫w,B/((m:ℝ)+1)*(∑i : Fin 5,|c i w|) ∂ν:=integral_mono hsum.abs hiν hpt
    _≤∫w,B/((m:ℝ)+1)*(∑i : Fin 5,|c i w|) ∂μ:=
      integral_mono_measure hν (ae_of_all _ (fun w=>mul_nonneg hRn
        (Finset.sum_nonneg (fun i _=>abs_nonneg (c i w))))) (habs.const_mul _)
    _=_:=by rw [integral_const_mul,integral_finsetSum _ (fun i _=>(hc i).abs)]

end
end LSV
