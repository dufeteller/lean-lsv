import LSV.SpatialCoefficientError

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A measurable error envelope for evaluation along arbitrary paths in a
compact spatial interval. Its square is a local L1 coefficient error. -/
def spatialCoefficientError (C L : ℝ) (fn : ℕ → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (C * ∫ x in Icc (-L-1) (L+1), |fn n (t,x)-f (t,x)|)

theorem spatialCoefficientError_measurable (C L : ℝ) (fn : ℕ → ℝ × ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (hm : ∀ n, Measurable (fn n)) (hfm : Measurable f) (n : ℕ) :
    Measurable (spatialCoefficientError C L fn f n) := by
  have he : Measurable (fun z => |fn n z-f z|) := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hm n).sub hfm).norm
  have hi := (he.stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Icc (-L-1) (L+1)))).measurable
  exact (hi.const_mul C).sqrt

theorem spatialCoefficientError_sq (C L : ℝ) (hC : 0 ≤ C)
    (fn : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) (n : ℕ) (t : ℝ) :
    spatialCoefficientError C L fn f n t ^ 2 =
      C * ∫ x in Icc (-L-1) (L+1), |fn n (t,x)-f (t,x)| := by
  exact Real.sq_sqrt (mul_nonneg hC (integral_nonneg (fun _ => abs_nonneg _)))

/-- All-time measurable envelopes, with a single null set of times and a
vanishing L2 time budget. The only continuity used is spatial continuity
of the selected representative for almost every time. -/
theorem bounded_lipschitz_spatial_error
    (fn : ℕ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ)
    (hm : ∀ n, Measurable (fn n)) (hfm : Measurable f)
    (K : ℝ≥0) (hLip : ∀ n t, LipschitzWith K (fun x => fn n (t,x)))
    (hc : ∀ᵐ t ∂volume, Continuous (fun x => f (t,x)))
    (B : ℝ) (hB : 0 ≤ B) (hbn : ∀ n z, |fn n z| ≤ B) (hb : ∀ z, |f z| ≤ B)
    (ht : ∀ᵐ z ∂volume, Tendsto (fun n => fn n z) atTop (𝓝 (f z)))
    (T L : ℝ) :
    (∀ n, Measurable (spatialCoefficientError (4*(K:ℝ)+4*B+2) L fn f n)) ∧
    (∀ᵐ t ∂volume, ∀ n x, |x| ≤ L →
      |fn n (t,x)-f (t,x)| ≤ spatialCoefficientError (4*(K:ℝ)+4*B+2) L fn f n t) ∧
    Tendsto (fun n => ∫ t in Icc 0 T,
      spatialCoefficientError (4*(K:ℝ)+4*B+2) L fn f n t ^ 2) atTop (𝓝 0) := by
  let C := 4*(K:ℝ)+4*B+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have htprod := ht
  rw [Measure.volume_eq_prod ℝ ℝ] at htprod
  refine ⟨fun n => spatialCoefficientError_measurable C L fn f hm hfm n,?_,?_⟩
  · filter_upwards [hc,Measure.ae_ae_of_ae_prod htprod] with t hct htt
    obtain ⟨-,hft⟩ := lipschitz_ae_tendsto_everywhere (fun n x => fn n (t,x))
      (fun x => f (t,x)) K (fun n => hLip n t) hct htt
    intro n x hx
    have hbound : ∀ y, |fn n (t,y)-f (t,y)| ≤ 2*B := fun y =>
      (abs_sub _ _).trans (by linarith [hbn n (t,y),hb (t,y)])
    have hs := lipschitz_local_error_square (fun y => fn n (t,y)-f (t,y))
      (K+K) ((hLip n t).sub hft) (2*B) (by positivity) hbound L x hx
    have he := spatialCoefficientError_sq C L hC fn f n t
    have hn : 0 ≤ spatialCoefficientError C L fn f n t := Real.sqrt_nonneg _
    have hconst : 2*((K+K:ℝ≥0):ℝ)+2*(2*B)+2=C := by dsimp [C]; push_cast; ring
    rw [hconst] at hs
    nlinarith [abs_nonneg (fn n (t,x)-f (t,x))]
  · let R := Icc (0:ℝ) T ×ˢ Icc (-L-1) (L+1)
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    letI : IsFiniteMeasure (volume.restrict R) :=
      isFiniteMeasure_restrict.mpr hR.measure_lt_top.ne
    have htL := bounded_coefficients_ae_tendsto_L1 (volume.restrict R) fn f
      (fun n => (hm n).aestronglyMeasurable) hfm.aestronglyMeasurable B B
      (fun n => ae_of_all _ (hbn n)) (ae_of_all _ hb) (ht.filter_mono ae_restrict_le)
    have hlim := htL.const_mul C
    simp only [mul_zero] at hlim
    apply hlim.congr'
    apply Eventually.of_forall
    intro n
    have hi : IntegrableOn (fun z => |fn n z-f z|) R volume := by
      have he : Measurable (fun z => |fn n z-f z|) := by
        simpa only [Real.norm_eq_abs,Pi.sub_apply] using ((hm n).sub hfm).norm
      apply (integrable_const (2*B)).mono' he.aestronglyMeasurable
      apply ae_of_all
      intro z
      simpa only [Real.norm_eq_abs,abs_abs] using
        (abs_sub (fn n z) (f z)).trans (by linarith [hbn n z,hb z])
    have hprod : Integrable (fun z => |fn n z-f z|)
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc (-L-1) (L+1)))) := by
      rw [Measure.prod_restrict,← Measure.volume_eq_prod ℝ ℝ]
      exact hi
    change C*(∫ z in R, |fn n z-f z|)=
      ∫ t in Icc 0 T, spatialCoefficientError C L fn f n t ^ 2
    rw [show (∫ z in R, |fn n z-f z|)=
      ∫ t in Icc 0 T, ∫ x in Icc (-L-1) (L+1), |fn n (t,x)-f (t,x)| by
        rw [← integral_prod _ hprod,Measure.prod_restrict,← Measure.volume_eq_prod ℝ ℝ]]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun t => (spatialCoefficientError_sq C L hC fn f n t).symm)

end
end LSV
