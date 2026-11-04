import LSV.WeakInversePowerChain
import LSV.SpaceTimeRootWeakGradientLimit

open MeasureTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section

/-- Recover the original density and its L1 weak derivative from one of
its actual Lr root derivatives. The same p is used; no raw derivative,
extra exponent or additional moment is an input. -/
theorem spaceTime_inverse_root_chain (κ : Measure ℝ) [SFinite κ]
    (p G : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (hr : 1<r)
    (hp : Integrable p (κ.prod volume)) (hp0 : ∀ᵐ w ∂κ.prod volume,0≤p w)
    (hroot : MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume))
    (hG : MemLp G (ENNReal.ofReal r) (κ.prod volume)) (v : ℝ×ℝ)
    (hw : ∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
      (fun z=>G (t,z)) v) :
    let D:=fun w=>r*((p w)^(1/r))^(r-1)*G w
    Integrable D (κ.prod volume) ∧
    (∀ᵐ t ∂κ,Integrable (fun z=>p (t,z)) volume ∧
      Integrable (fun z=>D (t,z)) volume ∧
      HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>D (t,z)) v) ∧
    Integrable (fun t=>(∫ z,|p (t,z)|)+(∫ z,|D (t,z)|)) κ := by
  let D:=fun w=>r*((p w)^(1/r))^(r-1)*G w
  have hroot0 : ∀ᵐ w ∂κ.prod volume,0≤(p w)^(1/r):=
    hp0.mono (fun w hw=>Real.rpow_nonneg hw _)
  have hDi : Integrable D (κ.prod volume):=
    (inverse_power_gradient_integrable (κ.prod volume) _ G r hr hroot hG hroot0).2
  refine ⟨hDi,?_,hp.abs.integral_prod_left.add hDi.abs.integral_prod_left⟩
  filter_upwards [hp.prod_right_ae,hDi.prod_right_ae,Measure.ae_ae_of_ae_prod hp0,
    memLp_spatial_fibres κ _ r hr hroot,memLp_spatial_fibres κ G r hr hG,hw]
    with t hpt hDt hp0t hrt hGt hwt
  have he : ∀ᵐ z ∂volume,((p (t,z))^(1/r))^r=p (t,z):=hp0t.mono (fun z hz=>by
    rw [←Real.rpow_mul hz,one_div_mul_cancel (by linarith : r≠0),Real.rpow_one])
  have hh:=weak_inverse_power_chain _ _ r hr hrt.1 hGt.1
    (hp0t.mono (fun z hz=>Real.rpow_nonneg hz _)) v hwt
  refine ⟨hpt,hDt,hpt.locallyIntegrable,hDt.locallyIntegrable,?_⟩
  intro φ
  have hi:=hh.2.2.2.2 φ
  have heint : (∫ z,((p (t,z))^(1/r))^r*smoothTestDerivative v φ z)=
      ∫ z,p (t,z)*smoothTestDerivative v φ z:=integral_congr_ae
    (he.mono (fun z hz=>congrArg (fun a : ℝ=>a*smoothTestDerivative v φ z) hz))
  rw [heint] at hi
  exact hi

/-- Both coordinate derivatives of p are obtained from its root. This is
the full L1(time;W1,1(space)) conclusion, expressed by actual weak fields
and the integrability of the spatial W1,1 norm. -/
theorem spaceTime_inverse_root_chain_coordinates (κ : Measure ℝ) [SFinite κ]
    (p Gx Gy : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (hr : 1<r)
    (hp : Integrable p (κ.prod volume)) (hp0 : ∀ᵐ w ∂κ.prod volume,0≤p w)
    (hroot : MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume))
    (hGx : MemLp Gx (ENNReal.ofReal r) (κ.prod volume))
    (hGy : MemLp Gy (ENNReal.ofReal r) (κ.prod volume))
    (hwx : ∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
      (fun z=>Gx (t,z)) (1,0))
    (hwy : ∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r))
      (fun z=>Gy (t,z)) (0,1)) :
    let Dx:=fun w=>r*((p w)^(1/r))^(r-1)*Gx w
    let Dy:=fun w=>r*((p w)^(1/r))^(r-1)*Gy w
    Integrable Dx (κ.prod volume) ∧ Integrable Dy (κ.prod volume) ∧
    (∀ᵐ t ∂κ,Integrable (fun z=>p (t,z)) volume ∧
      Integrable (fun z=>Dx (t,z)) volume ∧ Integrable (fun z=>Dy (t,z)) volume ∧
      HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>Dx (t,z)) (1,0) ∧
      HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>Dy (t,z)) (0,1)) ∧
    Integrable (fun t=>(∫ z,|p (t,z)|)+(∫ z,|Dx (t,z)|)+(∫ z,|Dy (t,z)|)) κ := by
  obtain ⟨hx,hxf,hxnorm⟩:=spaceTime_inverse_root_chain κ p Gx r hr hp hp0 hroot hGx (1,0) hwx
  obtain ⟨hy,hyf,-⟩:=spaceTime_inverse_root_chain κ p Gy r hr hp hp0 hroot hGy (0,1) hwy
  refine ⟨hx,hy,?_,hxnorm.add hy.abs.integral_prod_left⟩
  filter_upwards [hxf,hyf] with t ht h't
  exact ⟨ht.1,ht.2.1,h't.2.1,ht.2.2,h't.2.2⟩

/-- A mass plus the original r-gradient budget controls the raw L1
budget quantitatively. No further density moment is involved. -/
theorem spaceTime_inverse_root_L1_bound (κ : Measure ℝ) [SFinite κ]
    (p G : ℝ×(ℝ×ℝ)→ℝ) (r : ℝ) (hr : 1<r)
    (hp0 : ∀ᵐ w ∂κ.prod volume,0≤p w)
    (hroot : MemLp (fun w=>(p w)^(1/r)) (ENNReal.ofReal r) (κ.prod volume))
    (hG : MemLp G (ENNReal.ofReal r) (κ.prod volume)) :
    (∫ w,|r*((p w)^(1/r))^(r-1)*G w| ∂κ.prod volume)≤
      (r-1)*(∫ w,p w ∂κ.prod volume)+(∫ w,|G w|^r ∂κ.prod volume) := by
  have hroot0 : ∀ᵐ w ∂κ.prod volume,0≤(p w)^(1/r):=
    hp0.mono (fun w hw=>Real.rpow_nonneg hw _)
  have hh:=inverse_power_gradient_L1_bound (κ.prod volume) _ G r hr hroot hG hroot0
  have he : (∫ w,((p w)^(1/r))^r ∂κ.prod volume)=∫ w,p w ∂κ.prod volume:=by
    apply integral_congr_ae
    filter_upwards [hp0] with w hw
    rw [←Real.rpow_mul hw,one_div_mul_cancel (by linarith : r≠0),Real.rpow_one]
  rwa [he] at hh

/-- Exact root-gradient closure together with L1(time;W1,1(space)) for
the same density. The approximating gradient budget is used at r itself;
no second root moment or higher inverse-weight exponent is requested. -/
theorem spaceTime_density_root_and_raw_gradient_limit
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
    ∃ G : ℝ×(ℝ×ℝ)→ℝ,Measurable G ∧ MemLp G (ENNReal.ofReal r) (κ.prod volume) ∧
      Integrable (fun w=>|G w|^r) (κ.prod volume) ∧ (∫ w,|G w|^r ∂κ.prod volume)≤E ∧
      (∀ᵐ t ∂κ,HasWeakDirectionalDerivative (fun z=>(p (t,z))^(1/r)) (fun z=>G (t,z)) v) ∧
      let D:=fun w=>r*((p w)^(1/r))^(r-1)*G w
      Integrable D (κ.prod volume) ∧
      (∀ᵐ t ∂κ,Integrable (fun z=>p (t,z)) volume ∧
        Integrable (fun z=>D (t,z)) volume ∧
        HasWeakDirectionalDerivative (fun z=>p (t,z)) (fun z=>D (t,z)) v) ∧
      Integrable (fun t=>(∫ z,|p (t,z)|)+(∫ z,|D (t,z)|)) κ := by
  obtain ⟨hroot,ht,G,hGm,hG,hGi,hGb,hweak,hfib⟩:=spaceTime_density_root_gradient_limit
    κ pn p hpn hp hpn0 hp0 hs r hr v gn hg E hE hgi hibp
  exact ⟨hroot,ht,G,hGm,hG,hGi,hGb,hfib,
    spaceTime_inverse_root_chain κ p G r hr hp hp0 hroot hG v hfib⟩

end
end LSV
