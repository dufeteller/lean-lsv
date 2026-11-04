import LSV.PlanarPathCoefficientIntegral
import LSV.PlanarGaussianPathEuler
import LSV.ScalarEulerBracketError
import LSV.ScalarPathBracketTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace LSV
noncomputable section

/-- The same two-coordinate polygonal path, on the real time line. -/
def planarPolygonalReal (N : ℕ) (h : ℝ) (z : ℕ→ℝ×ℝ) (s : ℝ) : ℝ×ℝ :=
  (scalarPolygonal N h (fun k=>(z k).1) s,scalarPolygonal N h (fun k=>(z k).2) s)

theorem planarPolygonalReal_continuous (N : ℕ) (h : ℝ) (z : ℕ→ℝ×ℝ) :
    Continuous (planarPolygonalReal N h z) := by
  unfold planarPolygonalReal
  apply Continuous.prodMk
  · exact (scalarPolygonal_joint_continuous N h).comp
      ((continuous_const (y:=fun k=>(z k).1)).prodMk continuous_id)
  · exact (scalarPolygonal_joint_continuous N h).comp
      ((continuous_const (y:=fun k=>(z k).2)).prodMk continuous_id)

theorem planarPolygonalReal_cell_bound (N k : ℕ) (hk : k<N) (h : ℝ) (hh : 0<h)
    (s : ℝ) (hs : (k:ℝ)*h≤s) (hs' : s≤((k:ℝ)+1)*h) (z : ℕ→ℝ×ℝ) :
    dist (planarPolygonalReal N h z s) (z k)≤‖z (k+1)-z k‖ := by
  rw [dist_eq_norm]
  change max |scalarPolygonal N h (fun j=>(z j).1) s-(z k).1|
    |scalarPolygonal N h (fun j=>(z j).2) s-(z k).2|≤
    max |(z (k+1)).1-(z k).1| |(z (k+1)).2-(z k).2|
  exact max_le_max
    (scalarPolygonal_cell_bound N k hk h hh s hs hs' (fun j=>(z j).1))
    (scalarPolygonal_cell_bound N k hk h hh s hs hs' (fun j=>(z j).2))

/-- Finite time-cell additivity under an a.e. bound, so no exceptional
time sections are silently replaced by pointwise bounded coefficients. -/
theorem ae_bounded_cell_integrals_sum (f : ℝ→ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ᵐs∂volume,‖f s‖≤B) (h : ℝ) (hh : 0<h) (n : ℕ) :
    (∑k∈Finset.range n,∫s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),f s)=
      ∫s in Ioc 0 ((n:ℝ)*h),f s := by
  have hcell (k : ℕ) : (k:ℝ)*h≤((k+1:ℕ):ℝ)*h:=by push_cast; nlinarith
  have hi (k : ℕ) : IntervalIntegrable f volume ((k:ℝ)*h) (((k+1:ℕ):ℝ)*h) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell k)).mpr
    exact (integrable_const B).mono' hf.aestronglyMeasurable (ae_restrict_of_ae hb)
  have he:=intervalIntegral.sum_integral_adjacent_intervals (a:=fun k:ℕ=>(k:ℝ)*h)
    (n:=n) (fun k _=>hi k)
  simp_rw [intervalIntegral.integral_of_le (hcell _)] at he
  simp only [Nat.cast_zero,zero_mul] at he
  rw [intervalIntegral.integral_of_le (show (0:ℝ)≤(n:ℝ)*h by positivity)] at he
  simpa using he

/-- The actual frozen primitive of a coefficient in the Gaussian Euler chain. -/
def planarFrozenCoefficientSum (c : ℝ×(ℝ×ℝ)→ℝ) (h : ℝ) (n : ℕ)
    (z : ℕ→ℝ×ℝ) : ℝ := ∑k∈Finset.range n,planarCellIntegral c ((k:ℝ)*h) h (z k)

theorem planarFrozenCoefficientSum_measurable (c : ℝ×(ℝ×ℝ)→ℝ)
    (hc : Measurable c) (h : ℝ) (n : ℕ) : Measurable (planarFrozenCoefficientSum c h n) := by
  unfold planarFrozenCoefficientSum
  exact Finset.measurable_sum _ (fun k _=>
    (planarCellIntegral_measurable c hc ((k:ℝ)*h) h).comp (measurable_pi_apply k))

theorem planarPolygonal_cell_coefficient_error (c : ℝ×(ℝ×ℝ)→ℝ)
    (hc : Measurable c) (B : ℝ) (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (L : ℝ≥0) (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (N k : ℕ) (hk : k<N) (h : ℝ) (hh : 0<h) (z : ℕ→ℝ×ℝ) :
    |(∫s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),c (s,planarPolygonalReal N h z s))-
      (∫s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),c (s,z k))|≤h*(L:ℝ)*‖z (k+1)-z k‖ := by
  have hi (f : ℝ→ℝ×ℝ) (hf : Measurable f) :
      IntegrableOn (fun s=>c (s,f s)) (Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h)) := by
    apply (integrable_const B).mono' (hc.comp (measurable_id.prodMk hf)).aestronglyMeasurable
    exact ae_restrict_of_ae (hb.mono (fun s hs=>hs _))
  rw [←integral_sub (hi _ (planarPolygonalReal_continuous N h z).measurable)
    (hi _ measurable_const),←Real.norm_eq_abs]
  have he : ∀ᵐs∂volume.restrict (Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h)),
      ‖c (s,planarPolygonalReal N h z s)-c (s,z k)‖≤(L:ℝ)*‖z (k+1)-z k‖ := by
    filter_upwards [ae_restrict_of_ae hL,ae_restrict_mem measurableSet_Ioc] with s hs hst
    have hx:=(hs.dist_le_mul (planarPolygonalReal N h z s) (z k)).trans
      (mul_le_mul_of_nonneg_left (planarPolygonalReal_cell_bound N k hk h hh s hst.1.le hst.2 z)
        L.coe_nonneg)
    simpa only [dist_eq_norm] using hx
  have hn:=norm_integral_le_of_norm_le_const he
  have hlen : ((k:ℝ)+1)*h-(k:ℝ)*h=h:=by ring
  simp only [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,hlen,
    ENNReal.toReal_ofReal hh.le] at hn
  exact hn.trans_eq (by ring)

/-- Quantitative spatial freezing error for the real, cell-integrated Euler
coefficients. The estimate uses no continuity in time. -/
theorem planarPolygonal_coefficient_error (c : ℝ×(ℝ×ℝ)→ℝ)
    (hc : Measurable c) (B : ℝ) (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (L : ℝ≥0) (hL : ∀ᵐs∂volume,LipschitzWith L (fun z=>c (s,z)))
    (N n : ℕ) (hn : n≤N) (h : ℝ) (hh : 0<h) (z : ℕ→ℝ×ℝ) :
    |(∫s in Ioc 0 ((n:ℝ)*h),c (s,planarPolygonalReal N h z s))-
      planarFrozenCoefficientSum c h n z|≤h*(L:ℝ)*(∑k∈Finset.range n,‖z (k+1)-z k‖) := by
  have hp:Measurable (fun s=>c (s,planarPolygonalReal N h z s)):=
    hc.comp (measurable_id.prodMk (planarPolygonalReal_continuous N h z).measurable)
  rw [←ae_bounded_cell_integrals_sum _ hp B (hb.mono (fun s hs=>hs _)) h hh n]
  have he : planarFrozenCoefficientSum c h n z=
      ∑k∈Finset.range n,∫s in Ioc ((k:ℝ)*h) (((k:ℝ)+1)*h),c (s,z k) := by
    unfold planarFrozenCoefficientSum planarCellIntegral
    congr 1
    funext k
    rw [show (k:ℝ)*h+h=((k:ℝ)+1)*h by ring]
  rw [he,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc (∑k∈Finset.range n,|_ - _|)≤∑k∈Finset.range n,h*(L:ℝ)*‖z (k+1)-z k‖ := by
        apply Finset.sum_le_sum
        intro k hk
        exact planarPolygonal_cell_coefficient_error c hc B hb L hL N k
          ((Finset.mem_range.mp hk).trans_le hn) h hh z
    _=_:=by rw [Finset.mul_sum]

/-- Exact identification of the real-time and continuous-path primitives
up to a covered grid endpoint. -/
theorem planarPathCoefficientIntegral_polygonal (c : ℝ×(ℝ×ℝ)→ℝ)
    (T : ℝ) (hT : 0≤T) (N : ℕ) (h : ℝ) (t : Icc (0:ℝ) T) (z : ℕ→ℝ×ℝ) :
    planarPathCoefficientIntegral c T hT t (planarPolygonalPath T N h z)=
      ∫s in Ioc 0 t.1,c (s,planarPolygonalReal N h z s) := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsT:s∈Icc 0 T:=⟨hs.1.le,hs.2.trans t.property.2⟩
  change c (s,planarPolygonalReal N h z (scalarTimeClamp T hT s).1)=_
  rw [scalarTimeClamp_value T hT s hsT]

/-- The integrated coefficient is Lipschitz in its terminal time as well;
only a common a.e. time bound is needed. -/
theorem planarPathCoefficientIntegral_time_bound
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (B : ℝ)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤B)
    (T : ℝ) (hT : 0≤T) (s t : ℝ) (hs : 0≤s) (ht : 0≤t)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    |planarPathCoefficientIntegral c T hT t f-
      planarPathCoefficientIntegral c T hT s f|≤B*|t-s| := by
  have hi (u : ℝ) (hu : 0≤u) :
      IntervalIntegrable (fun r=>c (r,f (scalarTimeClamp T hT r))) volume 0 u :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mpr
      (planarPathCoefficientIntegral_integrable c hc B hb T hT u f)
  unfold planarPathCoefficientIntegral
  rw [←intervalIntegral.integral_of_le ht,←intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_interval_sub_left (hi t ht) (hi s hs),←Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
  filter_upwards [hb] with r hr
  exact fun _=>hr _

end
end LSV
