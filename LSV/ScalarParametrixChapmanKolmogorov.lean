import LSV.ScalarParametrixMixtureDensity
import LSV.ScalarSignedParametrixTimeShift
import LSV.ScalarSignedParametrixContinuity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

/-- A proved finite-horizon Gaussian bound supplies a single integrable
majorant for terminal spatial continuity of a kernel averaged against an
arbitrary L1 function. No continuity of the integral is assumed. -/
theorem scalarSignedParametrix_integral_continuous_terminal
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀r∈Icc 0 T,∀z,lo≤a (r,z) ∧ a (r,z)≤hi)
    (K : ℝ≥0) (hK : ∀r∈Icc 0 T,LipschitzWith K (fun z=>a (r,z)))
    (s t : ℝ) (hs : 0≤s) (hst : s<t) (ht : t≤T)
    (f : ℝ→ℝ) (hf : Integrable f) :
    Continuous (fun y=>∫z,f z*scalarSignedParametrix a ((s,t),(z,y))) := by
  have hhi : 0<hi := hlo.trans_le ((hb s ⟨hs,hst.le.trans ht⟩ 0).1.trans
    (hb s ⟨hs,hst.le.trans ht⟩ 0).2)
  let B:=scalarFrozenLeadingBudget lo hi T*gaussianTimeGlobalBudget (scalarFrozenDefectBudget lo hi T K) T
  let M:=B*gaussianHeatKernel (4*hi*(t-s)) 0
  have hB : 0≤B := mul_nonneg (scalarFrozenLeadingBudget_nonneg lo hi T)
    (gaussianTimeGlobalBudget_pos _ _).le
  have hgb:=scalarSignedParametrix_global_gaussian_bound a ha lo hi T hlo hhi hb K hK
  have hbound (z y : ℝ) : |scalarSignedParametrix a ((s,t),(z,y))|≤M := by
    have h:=hgb s t hs hst ht z y
    simp only [gaussianSpaceTimeKernel,gaussianTimeKernel_one,one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (gaussianHeatKernel_le_center _ _ (by positivity)) hB)
  have hpc:=scalarSignedParametrix_continuous_spatial a ha lo hi T hlo hb K hK s t hs hst ht
  apply continuous_of_dominated
    (fun y=>hf.aestronglyMeasurable.mul ((hpc.comp (continuous_id.prodMk continuous_const)).measurable.aestronglyMeasurable))
    (fun y=>ae_of_all _ (fun z=>by
      simpa only [Pi.mul_apply,Function.comp_def,id_eq,Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (hbound z y) (abs_nonneg (f z))))
    (hf.abs.mul_const M)
  exact ae_of_all _ (fun z=>continuous_const.mul (hpc.comp (continuous_const.prodMk continuous_id)))

/-- Restarting the same Dirac-initial Fokker--Planck curve and applying the
proved arbitrary-law representation yields Chapman--Kolmogorov almost
everywhere. Both kernels are the actual summed Picard series. -/
theorem HasScalarScoreDensityCurve.signedParametrix_chapmanKolmogorov_ae
    {q : ℝ→ProbabilityMeasure ℝ} {a : ℝ × ℝ→ℝ} {T : ℝ}
    (hcurve : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo)
    (hb : ∀r∈Icc 0 T,∀z,lo≤a (r,z) ∧ a (r,z)≤hi)
    (K : ℝ≥0) (hK : ∀r∈Icc 0 T,LipschitzWith K (fun z=>a (r,z)))
    (x : ℝ) (hq0 : (q 0:Measure ℝ)=Measure.dirac x)
    (u t : ℝ) (hu : 0<u) (hut : u<t) (ht : t≤T) :
    ∀ᵐ y,scalarSignedParametrix a ((0,t),(x,y))=
      ∫z,scalarSignedParametrix a ((0,u),(x,z))*scalarSignedParametrix a ((u,t),(z,y)) := by
  have huT : u∈Icc 0 T:=⟨hu.le,hut.le.trans ht⟩
  have hhi : 0<hi:=hlo.trans_le ((hb u huT 0).1.trans (hb u huT 0).2)
  have hab (r : ℝ) (hr : r∈Icc 0 T) (z : ℝ) : |a (r,z)|≤hi := by
    rw [abs_of_nonneg (hlo.le.trans (hb r hr z).1)]
    exact (hb r hr z).2
  have hshift:=scalar_score_density_curve_timeShift q a T hi ha hhi.le hab hcurve u huT
  have hshiftid:=hshift.signedParametrixMixture
    (scalarTimeShiftCoefficient_measurable a ha u) lo hi hlo
    (scalarTimeShiftCoefficient_bounds a T u lo hi huT hb) K
    (scalarTimeShiftCoefficient_lipschitz a T u K huT hK)
  have hm:=hshiftid (t-u) ⟨sub_pos.mpr hut,by linarith⟩
  simp only [scalarParametrixInitialMixture,scalarTimeShiftCurve,add_zero] at hm
  simp_rw [scalarSignedParametrix_timeShift,add_zero,add_sub_cancel] at hm
  have hid:=hcurve.signedParametrix ha lo hi hlo hb K hK x hq0
  have huD:=hid u ⟨hu,hut.le.trans ht⟩
  have htD:=hid t ⟨hu.trans hut,ht⟩
  have hpm : Measurable (fun z=>scalarSignedParametrix a ((0,u),(x,z))) :=
    (scalarSignedParametrix_measurable a ha).comp (by fun_prop)
  have hqt (y : ℝ) : (∫z,scalarSignedParametrix a ((u,t),(z,y)) ∂(q u:Measure ℝ))=
      ∫z,scalarSignedParametrix a ((0,u),(x,z))*scalarSignedParametrix a ((u,t),(z,y)) := by
    rw [← huD.2.2.2]
    exact integral_withDensity_ofReal volume _ hpm.aemeasurable huD.2.1 _
  have hM : Measurable (fun y=>∫z,scalarSignedParametrix a ((u,t),(z,y)) ∂(q u:Measure ℝ)) := by
    have hmjoint : Measurable (fun w : ℝ × ℝ=>scalarSignedParametrix a ((u,t),(w.2,w.1))) :=
      (scalarSignedParametrix_measurable a ha).comp (by fun_prop)
    exact (hmjoint.stronglyMeasurable.integral_prod_right' (ν:=(q u:Measure ℝ))).measurable
  have hpt : Measurable (fun y=>scalarSignedParametrix a ((0,t),(x,y))) :=
    (scalarSignedParametrix_measurable a ha).comp (by fun_prop)
  have hme:= (withDensity_eq_iff_of_sigmaFinite hpt.ennreal_ofReal.aemeasurable hM.ennreal_ofReal.aemeasurable).mp
    (htD.2.2.2.trans hm.2.2.2.symm)
  filter_upwards [hme,htD.2.1,hm.2.1] with y hy hp0 hM0
  have hreal:=congrArg ENNReal.toReal hy
  simp only [ENNReal.toReal_ofReal hp0,ENNReal.toReal_ofReal hM0] at hreal
  exact hreal.trans (hqt y)

/-- Spatial continuity removes the null set from the derived semigroup
identity. The convolution continuity is proved by domination above. -/
theorem HasScalarScoreDensityCurve.signedParametrix_chapmanKolmogorov
    {q : ℝ→ProbabilityMeasure ℝ} {a : ℝ × ℝ→ℝ} {T : ℝ}
    (hcurve : HasScalarScoreDensityCurve q a T) (ha : Measurable a)
    (lo hi : ℝ) (hlo : 0<lo)
    (hb : ∀r∈Icc 0 T,∀z,lo≤a (r,z) ∧ a (r,z)≤hi)
    (K : ℝ≥0) (hK : ∀r∈Icc 0 T,LipschitzWith K (fun z=>a (r,z)))
    (x : ℝ) (hq0 : (q 0:Measure ℝ)=Measure.dirac x)
    (u t : ℝ) (hu : 0<u) (hut : u<t) (ht : t≤T) :
    ∀y,scalarSignedParametrix a ((0,t),(x,y))=
      ∫z,scalarSignedParametrix a ((0,u),(x,z))*scalarSignedParametrix a ((u,t),(z,y)) := by
  have hae:=hcurve.signedParametrix_chapmanKolmogorov_ae ha lo hi hlo hb K hK x hq0 u t hu hut ht
  have hc : Continuous (fun y=>scalarSignedParametrix a ((0,t),(x,y))) :=
    (scalarSignedParametrix_continuous_spatial a ha lo hi T hlo hb K hK 0 t le_rfl (hu.trans hut) ht).comp
      (continuous_const.prodMk continuous_id)
  have hfi:=((hcurve.signedParametrix ha lo hi hlo hb K hK x hq0) u ⟨hu,hut.le.trans ht⟩).1
  have hconv:=scalarSignedParametrix_integral_continuous_terminal a ha lo hi T hlo hb K hK
    u t hu.le hut ht _ hfi
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq hae hc hconv)


/-- The derived identity at an arbitrary initial time, using a genuine
Dirac-initial curve for the time-translated coefficient. The separate
construction of that curve can instantiate this theorem directly. -/
theorem scalarSignedParametrix_chapmanKolmogorov_of_shifted_curve
    (a : ℝ × ℝ→ℝ) (ha : Measurable a) (lo hi T : ℝ) (hlo : 0<lo)
    (hb : ∀r∈Icc 0 T,∀z,lo≤a (r,z) ∧ a (r,z)≤hi)
    (K : ℝ≥0) (hK : ∀r∈Icc 0 T,LipschitzWith K (fun z=>a (r,z)))
    (s u t x : ℝ) (hs : 0≤s) (hsu : s<u) (hut : u<t) (ht : t≤T)
    (q : ℝ→ProbabilityMeasure ℝ)
    (hcurve : HasScalarScoreDensityCurve q (scalarTimeShiftCoefficient a s) (T-s))
    (hq0 : (q 0:Measure ℝ)=Measure.dirac x) :
    ∀y,scalarSignedParametrix a ((s,t),(x,y))=
      ∫z,scalarSignedParametrix a ((s,u),(x,z))*scalarSignedParametrix a ((u,t),(z,y)) := by
  have hsT : s∈Icc 0 T:=⟨hs,(hsu.trans hut).le.trans ht⟩
  have he:=hcurve.signedParametrix_chapmanKolmogorov
    (scalarTimeShiftCoefficient_measurable a ha s) lo hi hlo
    (scalarTimeShiftCoefficient_bounds a T s lo hi hsT hb) K
    (scalarTimeShiftCoefficient_lipschitz a T s K hsT hK) x hq0 (u-s) (t-s)
    (sub_pos.mpr hsu) (by linarith) (by linarith)
  simpa only [scalarSignedParametrix_timeShift,add_zero,add_sub_cancel] using he

end
end LSV
