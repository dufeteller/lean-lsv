import LSV.GlobalLpWeakDerivative
import LSV.DensityRootStrongConvergence

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Bounded measurable tests supported in a finite-measure region belong
to every finite Lq space. This is a property of the tests, not a moment
assumption on the density or coefficients. -/
theorem memLp_of_bounded_finite_support
    (q : ℝ≥0∞) (A : Set Ω) (hA : MeasurableSet A) (hfin : μ A<∞)
    (f : Ω→ℝ) (hfm : Measurable f) (C : ℝ)
    (hb : ∀ z,|f z|≤C) (hs : Function.support f⊆A) : MemLp f q μ := by
  letI : IsFiniteMeasure (μ.restrict A):=⟨by
    simpa only [Measure.restrict_apply MeasurableSet.univ,univ_inter] using hfin⟩
  have hlocal : MemLp f q (μ.restrict A):=MemLp.of_bound hfm.aestronglyMeasurable C
    (ae_of_all _ (fun z=>by simpa only [Real.norm_eq_abs] using hb z))
  have hh:MemLp (A.indicator f) q μ:=(memLp_indicator_iff_restrict hA).mpr hlocal
  have he:A.indicator f=f:=indicator_eq_self.mpr hs
  rwa [he] at hh

/-- Strong Lr convergence pairs with the exact conjugate exponent. This
avoids asking for a global L1 bound on roots on the infinite spatial domain. -/
theorem lp_pairing_tendsto_of_power_distance
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (u : ℕ→Ω→ℝ) (p f : Ω→ℝ)
    (hu : ∀ n,MemLp (u n) (ENNReal.ofReal r) μ)
    (hp : MemLp p (ENNReal.ofReal r) μ) (hf : MemLp f (ENNReal.ofReal s) μ)
    (hs : Tendsto (fun n=>∫ z,|u n z-p z|^r ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n=>∫ z,u n z*f z ∂μ) atTop (𝓝 (∫ z,p z*f z ∂μ)) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s):=hrs.ennrealOfReal
  have hi (n : ℕ) : Integrable (fun z=>u n z*f z) μ:=memLp_one_iff_integrable.mp ((hu n).fun_mul hf)
  have hpi : Integrable (fun z=>p z*f z) μ:=memLp_one_iff_integrable.mp (hp.fun_mul hf)
  let C:=(∫ z,‖f z‖^s ∂μ)^(1/s)
  have hC:0≤C:=Real.rpow_nonneg (integral_nonneg (fun z=>Real.rpow_nonneg (norm_nonneg _) _)) _
  have hlim : Tendsto (fun n=>(∫ z,|u n z-p z|^r ∂μ)^(1/r)*C) atTop (𝓝 0):=by
    simpa only [zero_mul] using (hs.rpow_const_nhds_zero (one_div_pos.mpr hrs.pos)).mul_const C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n=>norm_nonneg _) (fun n=>?_) hlim
  rw [←integral_sub (hi n) hpi]
  calc
    ‖∫ z,u n z*f z-p z*f z ∂μ‖≤∫ z,‖u n z-p z‖*‖f z‖ ∂μ:=by
      simpa only [←sub_mul,norm_mul] using norm_integral_le_integral_norm (fun z=>u n z*f z-p z*f z)
    _ ≤ (∫ z,|u n z-p z|^r ∂μ)^(1/r)*C := by
      simpa only [C,Pi.sub_apply,Real.norm_eq_abs] using integral_mul_norm_le_Lp_mul_Lq hrs ((hu n).sub hp) hf

/-- Root-gradient closure on the whole space with the exact original
r-moment budget. Strong density convergence supplies all root pairings;
the actual weak derivative of this same root is then constructed. The
approximating weak identities and their uniform r-budget remain explicit
because they must be discharged by the chosen model's entropy estimates. -/
theorem density_root_weak_gradient_limit
    {T : Type*} [AddCommGroup T] [Module ℝ T]
    (A : ℕ→Set Ω) (hA : ∀ n,MeasurableSet (A n)) (hmono : Monotone A)
    (hcover : ⋃ n,A n=univ) (hfin : ∀ n,μ (A n)<∞)
    (r s : ℝ) (hrs : r.HolderConjugate s)
    (pn : ℕ→Ω→ℝ) (p : Ω→ℝ) (gn : ℕ→Ω→ℝ)
    (hpn : ∀ n,Integrable (pn n) μ) (hp : Integrable p μ)
    (hpn0 : ∀ n,∀ᵐ z ∂μ,0≤pn n z) (hp0 : ∀ᵐ z ∂μ,0≤p z)
    (hs : Tendsto (fun n=>∫ z,|pn n z-p z| ∂μ) atTop (𝓝 0))
    (test div : T→ₗ[ℝ](Ω→ℝ))
    (htm : ∀ t,Measurable (test t))
    (htb : ∀ t,∃ C : ℝ,0≤C ∧ ∀ z,|test t z|≤C)
    (hts : ∀ t,∃ n,Function.support (test t)⊆A n)
    (hdm : ∀ t,Measurable (div t))
    (hdb : ∀ t,∃ C : ℝ,0≤C ∧ ∀ z,|div t z|≤C)
    (hds : ∀ t,∃ n,Function.support (div t)⊆A n)
    (hg : ∀ n,MemLp (gn n) (ENNReal.ofReal r) μ)
    (E : ℝ) (hE : 0≤E) (hgi : ∀ n,(∫ z,|gn n z|^r ∂μ)≤E)
    (hibp : ∀ t,∀ᶠ n in atTop,
      (∫ z,gn n z*test t z ∂μ)=-(∫ z,(pn n z)^(1/r)*div t z ∂μ)) :
    MemLp (fun z=>(p z)^(1/r)) (ENNReal.ofReal r) μ ∧
    Tendsto (fun n=>∫ z,|(pn n z)^(1/r)-(p z)^(1/r)|^r ∂μ) atTop (𝓝 0) ∧
    ∃ D : Ω→ℝ,Measurable D ∧ MemLp D (ENNReal.ofReal r) μ ∧
      Integrable (fun z=>|D z|^r) μ ∧ (∫ z,|D z|^r ∂μ)≤E ∧
      ∀ t,(∫ z,D z*test t z ∂μ)=-(∫ z,(p z)^(1/r)*div t z ∂μ) := by
  letI : ENNReal.HolderConjugate (ENNReal.ofReal r) (ENNReal.ofReal s):=hrs.ennrealOfReal
  have hroot:=same_density_all_root_limits μ pn p hpn hp hpn0 hp0 hs r hrs.lt.le
  have hm (t : T) : MemLp (test t) (ENNReal.ofReal s) μ:=by
    obtain ⟨C,hC,hb⟩:=htb t
    obtain ⟨n,hs⟩:=hts t
    exact memLp_of_bounded_finite_support (ENNReal.ofReal s) (A n) (hA n) (hfin n) (test t) (htm t) C hb hs
  have hdmq (t : T) : MemLp (div t) (ENNReal.ofReal s) μ:=by
    obtain ⟨C,hC,hb⟩:=hdb t
    obtain ⟨n,hs⟩:=hds t
    exact memLp_of_bounded_finite_support (ENNReal.ofReal s) (A n) (hA n) (hfin n) (div t) (hdm t) C hb hs
  have hi (t : T) : Integrable (fun z=>(p z)^(1/r)*div t z) μ:=
    memLp_one_iff_integrable.mp (hroot.1.fun_mul (hdmq t))
  have hlim (t : T) : Tendsto (fun n=>∫ z,(pn n z)^(1/r)*div t z ∂μ) atTop
      (𝓝 (∫ z,(p z)^(1/r)*div t z ∂μ)):=
    lp_pairing_tendsto_of_power_distance r s hrs (fun n z=>(pn n z)^(1/r)) (fun z=>(p z)^(1/r))
      (div t) hroot.2.1 hroot.1 (hdmq t) hroot.2.2
  exact ⟨hroot.1,hroot.2.2,global_lp_weak_derivative_of_test_limit A hA hmono hcover hfin r s hrs
    (fun n z=>(pn n z)^(1/r)) (fun z=>(p z)^(1/r)) gn test div htm htb hts hm hi hlim hg E hE hgi hibp⟩

end
end LSV
