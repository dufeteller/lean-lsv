import LSV.ScalarWholeLineUniqueness
import LSV.GaussianTimeConvolution

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Clip only null exceptional values, and set the density to zero off the positive horizon. -/
def scalarScoreClippedDensity (p : ℝ × ℝ → ℝ) (T C : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1∈Ioc 0 T then min (p z) (1+C*(1+(1/z.1)^((1:ℝ)/2))) else 0

def scalarScorePointwiseBudget (T C : ℝ) : ℝ :=
  Real.sqrt Real.pi*((1+C)*Real.sqrt T+C)

theorem scalarScorePointwiseBudget_pos (T C : ℝ) (hC : 0<C) :
    0<scalarScorePointwiseBudget T C := by
  unfold scalarScorePointwiseBudget
  positivity

theorem scalarScoreClippedDensity_measurable (p : ℝ × ℝ → ℝ) (hp : Measurable p) (T C : ℝ) :
    Measurable (scalarScoreClippedDensity p T C) := by
  apply Measurable.ite (measurableSet_Ioc.preimage measurable_fst) _ measurable_const
  exact hp.min (measurable_const.add (measurable_const.mul
    (measurable_const.add ((measurable_const.div measurable_fst).pow_const ((1:ℝ)/2)))))

theorem scalarScoreClippedDensity_nonnegative (p : ℝ × ℝ → ℝ) (hp0 : ∀z,0≤p z)
    (T C : ℝ) (hC : 0≤C) (z : ℝ × ℝ) : 0≤scalarScoreClippedDensity p T C z := by
  unfold scalarScoreClippedDensity
  split_ifs with hz
  · exact le_min (hp0 z) (by have ht := hz.1;positivity)
  · exact le_rfl

theorem scalarScoreClippedDensity_ae_slice (p : ℝ × ℝ → ℝ) (T C t : ℝ)
    (ht : t∈Ioc 0 T)
    (hb : ∀ᵐ x ∂volume,p (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2))) :
    (fun x=>scalarScoreClippedDensity p T C (t,x))=ᵐ[volume](fun x=>p (t,x)) := by
  filter_upwards [hb] with x hx
  simp only [scalarScoreClippedDensity,ht,ite_true,min_eq_left hx]

theorem scalarScoreClippedDensity_slice
    (q : ℝ → ProbabilityMeasure ℝ) (p : ℝ × ℝ → ℝ) (T C t : ℝ)
    (ht : t∈Ioc 0 T)
    (hslice : volume.withDensity (fun x=>ENNReal.ofReal (p (t,x)))=(q t : Measure ℝ) ∧
      Integrable (fun x=>p (t,x)) ∧ (∫ x,p (t,x))=1 ∧
      (∀ᵐ x ∂volume,p (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2)))) :
    volume.withDensity (fun x=>ENNReal.ofReal (scalarScoreClippedDensity p T C (t,x)))=
      (q t : Measure ℝ) ∧
    Integrable (fun x=>scalarScoreClippedDensity p T C (t,x)) ∧
    (∫ x,scalarScoreClippedDensity p T C (t,x))=1 := by
  have he := scalarScoreClippedDensity_ae_slice p T C t ht hslice.2.2.2
  refine ⟨?_,hslice.2.1.congr he.symm,(integral_congr_ae he).trans hslice.2.2.1⟩
  exact (withDensity_congr_ae (he.fun_comp ENNReal.ofReal)).trans hslice.1

theorem scalarScoreClippedDensity_pointwise_bound
    (p : ℝ × ℝ → ℝ) (hp0 : ∀z,0≤p z) (T C : ℝ) (hC : 0≤C)
    (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) :
    |scalarScoreClippedDensity p T C (t,x)|≤
      scalarScorePointwiseBudget T C*gaussianTimeKernel (1/2) t := by
  rw [abs_of_nonneg (scalarScoreClippedDensity_nonnegative p hp0 T C hC (t,x))]
  have hclip : scalarScoreClippedDensity p T C (t,x)≤1+C*(1+(1/t)^((1:ℝ)/2)) := by
    simp only [scalarScoreClippedDensity,ht,ite_true]
    exact min_le_right _ _
  apply hclip.trans
  rw [← Real.sqrt_eq_rpow,Real.sqrt_div (by norm_num),Real.sqrt_one]
  rw [scalarScorePointwiseBudget,gaussianTimeKernel_half,
    show (-(1:ℝ)/2)=-(1/2) by norm_num,Real.rpow_neg ht.1.le,← Real.sqrt_eq_rpow]
  have hs := Real.sqrt_pos.mpr ht.1
  have hpi := Real.sqrt_pos.mpr Real.pi_pos
  have hroot := Real.sqrt_le_sqrt ht.2
  apply (mul_le_mul_iff_left₀ hs).mp
  field_simp
  nlinarith

/-- The analytic scalar curve admits a single jointly Borel representative with
an everywhere spatial envelope. Clipping preserves each positive-time law, not
only the occupation measure. -/
theorem scalar_score_density_exists_pointwise_envelope
    (q : ℝ → ProbabilityMeasure ℝ) (a : ℝ × ℝ → ℝ) (T : ℝ)
    (hq : HasScalarScoreDensityCurve q a T) :
    ∃ f : ℝ × ℝ → ℝ,∃ D : ℝ,0<D ∧ Measurable f ∧ (∀z,0≤f z) ∧
      (∀z,z.1∉Ioc 0 T → f z=0) ∧
      (∀ t∈Ioc 0 T,volume.withDensity (fun x=>ENNReal.ofReal (f (t,x)))=(q t : Measure ℝ) ∧
        Integrable (fun x=>f (t,x)) ∧ (∫ x,f (t,x))=1) ∧
      (∀ t∈Ioc 0 T,∀x,|f (t,x)|≤D*gaussianTimeKernel (1/2) t) := by
  obtain ⟨_,p,hp,hp0,C,hC,hslice,_⟩ := hq
  refine ⟨scalarScoreClippedDensity p T C,scalarScorePointwiseBudget T C,
    scalarScorePointwiseBudget_pos T C hC,scalarScoreClippedDensity_measurable p hp T C,
    scalarScoreClippedDensity_nonnegative p hp0 T C hC.le,?_,?_,?_⟩
  · intro z hz
    simp only [scalarScoreClippedDensity,hz,ite_false]
  · intro t ht
    exact scalarScoreClippedDensity_slice q p T C t ht (hslice t ht)
  · intro t ht x
    exact scalarScoreClippedDensity_pointwise_bound p hp0 T C hC.le t ht x

end
end LSV
