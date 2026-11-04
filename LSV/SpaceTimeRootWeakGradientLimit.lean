import LSV.LpWeakSpatialFibres

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- The exact exponent root-gradient limit for the spatial weak derivatives
on the whole space. Every spatial fibre uses the same density and the same
gradient on one common full-measure set of times. No global L1 root bound
or moment beyond the approximating r-gradient budget is required. -/
theorem spaceTime_density_root_gradient_limit
    (κ : Measure ℝ) [IsFiniteMeasure κ]
    (pn : ℕ→ℝ×(ℝ×ℝ)→ℝ) (p : ℝ×(ℝ×ℝ)→ℝ)
    (hpn : ∀ n,Integrable (pn n) (κ.prod volume)) (hp : Integrable p (κ.prod volume))
    (hpn0 : ∀ n,∀ᵐ w ∂κ.prod volume,0≤pn n w) (hp0 : ∀ᵐ w ∂κ.prod volume,0≤p w)
    (hs : Tendsto (fun n=>∫ w,|pn n w-p w| ∂κ.prod volume) atTop (𝓝 0))
    (r : ℝ) (hr : 1<r) (v : ℝ×ℝ) (gn : ℕ→ℝ×(ℝ×ℝ)→ℝ)
    (hg : ∀ n,MemLp (gn n) (ENNReal.ofReal r) (κ.prod volume))
    (E : ℝ) (hE : 0≤E) (hgi : ∀ n,(∫ w,|gn n w|^r ∂κ.prod volume)≤E)
    (hibp : ∀ φ : smoothCompactSpaceTimeTests,∀ᶠ n in atTop,
      (∫ w,gn n w*φ w ∂κ.prod volume)=
        -(∫ w,(pn n w)^(1/r)*spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume)) :
    MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume) ∧
    Tendsto (fun n=>∫ w,|(pn n w)^(1/r)-(p w)^(1/r)|^r ∂κ.prod volume) atTop (𝓝 0) ∧
    ∃ D : ℝ×(ℝ×ℝ)→ℝ,Measurable D ∧ MemLp D (ENNReal.ofReal r) (κ.prod volume) ∧
      Integrable (fun w=>|D w|^r) (κ.prod volume) ∧ (∫ w,|D w|^r ∂κ.prod volume)≤E ∧
      (∀ φ : smoothCompactSpaceTimeTests,(∫ w,D w*φ w ∂κ.prod volume)=
        -(∫ w,(p w)^(1/r)*spaceTimeTestSpatialDerivative v φ w ∂κ.prod volume)) ∧
      (∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r)) (fun z=>D (t,z)) v) := by
  let A (n : ℕ) : Set (ℝ×(ℝ×ℝ)):=Metric.closedBall 0 (n:ℝ)
  have hA (n : ℕ) : MeasurableSet (A n):=Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone A:=fun n m h=>Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have hcover : ⋃ n,A n=univ := by
    apply iUnion_eq_univ_iff.mpr
    intro w
    obtain ⟨n,hn⟩:=exists_nat_gt ‖w‖
    exact ⟨n,by simpa only [A,Metric.mem_closedBall,dist_zero_right] using hn.le⟩
  have hfin (n : ℕ) : (κ.prod (volume : Measure (ℝ×ℝ))) (A n)<∞:=
    (isCompact_closedBall (0:ℝ×(ℝ×ℝ)) (n:ℝ)).measure_lt_top
  have hbound (f : ℝ×(ℝ×ℝ)→ℝ) (hc : Continuous f) (hk : HasCompactSupport f) :
      ∃ C : ℝ,0≤C ∧ ∀ w,|f w|≤C:=by
    obtain ⟨C,hC⟩:=hk.exists_bound_of_continuous hc
    exact ⟨|C|,abs_nonneg C,fun w=>by simpa only [Real.norm_eq_abs] using (hC w).trans (le_abs_self C)⟩
  have hsupp (f : ℝ×(ℝ×ℝ)→ℝ) (hk : HasCompactSupport f) :
      ∃ n,Function.support f⊆A n := by
    obtain ⟨R,hR,hb⟩:=hk.isBounded.exists_pos_norm_lt
    obtain ⟨n,hn⟩:=exists_nat_gt R
    refine ⟨n,fun w hw=>?_⟩
    exact (Metric.mem_closedBall.trans (by simp only [dist_zero_right])).mpr
      ((hb w (subset_tsupport _ hw)).trans hn).le
  have hrs:r.HolderConjugate (Real.conjExponent r):=Real.HolderConjugate.conjExponent hr
  obtain ⟨hroot,hstrong,D,hDm,hDr,hDi,hDb,hweak⟩:=density_root_weak_gradient_limit
    A hA hmono hcover hfin r (Real.conjExponent r) hrs pn p gn hpn hp hpn0 hp0 hs
    spaceTimeTestValue (spaceTimeTestSpatialDerivative v)
    (fun φ=>φ.property.1.continuous.measurable)
    (fun φ=>hbound _ φ.property.1.continuous φ.property.2)
    (fun φ=>hsupp _ φ.property.2)
    (fun φ=>(spaceTimeTestSpatialDerivative_smooth v φ).continuous.measurable)
    (fun φ=>hbound _ (spaceTimeTestSpatialDerivative_smooth v φ).continuous
      (spaceTimeTestSpatialDerivative_compact v φ))
    (fun φ=>hsupp _ (spaceTimeTestSpatialDerivative_compact v φ)) hg E hE hgi hibp
  exact ⟨hroot,hstrong,D,hDm,hDr,hDi,hDb,hweak,
    lp_weak_spaceTime_spatial_fibres κ r (Real.conjExponent r) hrs
      (fun w=>(p w)^(1/r)) D hroot hDr v hweak⟩

end
end LSV
