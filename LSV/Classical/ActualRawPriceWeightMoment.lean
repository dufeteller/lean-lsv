import LSV.Classical.ActualRawPricePerspective

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

def rawPricePerspectiveMultiplier (L : S.StrongDensityLimit) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  (1+S.limitEntropyKField L (w.1,w.2.1))/S.actualPriceWeight L w

theorem rawPricePerspectiveMultiplier_measurable (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) : Measurable (S.rawPricePerspectiveMultiplier L) := by
  have hcoord : Measurable (fun w:(ℝ×ℝ)×ℝ=>(w.1.1,(w.1.2,w.2))):=
    measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have hp:=(Lp.stronglyMeasurable L.density).measurable.comp hcoord
  have hv:=hg.V.continuous.measurable.comp hcoord
  have hi : Measurable (S.limitSourceMoment L (fun w=>(g.timeV w)⁻¹)):=
    (hv.inv.mul hp).stronglyMeasurable.integral_prod_right'.measurable.div g.continuous_q.measurable
  have hK : Measurable (S.limitEntropyKField L):=
    ((S.limitConditionalMoment_measurable hg L).mul hi).sub measurable_const
  have htx : Measurable (fun w:ℝ×(ℝ×ℝ)=>(w.1,w.2.1)):=measurable_fst.prodMk measurable_snd.fst
  exact (measurable_const.add (hK.comp htx)).div
    (hg.V.continuous.measurable.div ((S.limitConditionalMoment_measurable hg L).comp htx))

/-- A quadratic moment of the auxiliary perspective multiplier follows
from fourth moments of the two genuine conditional weights. It does not
use a positive torus minimum of V or a bound on the scalar density. -/
theorem actual_raw_price_weight_square_slice (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ)
    (hp : Integrable (fun z=>L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly))
    (hp0 : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,0≤L.density (t,z))
    (hm : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      (∫ y in Icc 0 g.initial.Ly,L.density (t,(x,y)))=g.q (t,x))
    (hW : Integrable (fun z=>(S.actualPriceWeight L (t,z))⁻¹^(4:ℝ)*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly))
    (hH : Integrable (fun x=>g.q (t,x)*(1+S.limitEntropyKField L (t,x))^(4:ℝ))
      (volume.restrict (Icc 0 g.initial.Lx))) :
    Integrable (fun z=>|S.rawPricePerspectiveMultiplier L (t,z)|^(2:ℝ)*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
    (∫ z,|S.rawPricePerspectiveMultiplier L (t,z)|^(2:ℝ)*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      ((∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(1+S.limitEntropyKField L (t,x))^(4:ℝ))+
      ∫ z,(S.actualPriceWeight L (t,z))⁻¹^(4:ℝ)*L.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)/2 := by
  let μ:=volume.restrict (Icc 0 g.initial.Lx)
  let ν:=volume.restrict (Icc 0 g.initial.Ly)
  let H:=fun x=>1+S.limitEntropyKField L (t,x)
  let W:=fun z=>S.actualPriceWeight L (t,z)
  have hHm : Measurable H:=measurable_const.add (S.limitEntropyKField_slice_measurable hg L t)
  have hFm : AEStronglyMeasurable (fun z:ℝ×ℝ=>(H z.1)^4*L.density (t,z)) (μ.prod ν):=
    ((hHm.comp measurable_fst).pow_const 4).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hhi : Integrable (fun x=>g.q (t,x)*(H x)^4) μ:=by
    simpa only [Real.rpow_ofNat,H,μ] using hH
  have hfi : ∀ᵐ x ∂μ,Integrable (fun y=>(H x)^4*L.density (t,(x,y))) ν ∧
      (∫ y,(H x)^4*L.density (t,(x,y)) ∂ν)≤g.q (t,x)*(H x)^4:=by
    filter_upwards [hp.prod_right_ae,hm] with x hpx hmx
    refine ⟨hpx.const_mul _,?_⟩
    rw [integral_const_mul,hmx,mul_comm]
  obtain ⟨hiH,hbH⟩:=integrable_nonnegative_prod_of_fibre_bound μ ν _ _ hFm
    (hp0.mono (fun z hz=>mul_nonneg (by positivity) hz)) hhi hfi
  have hiW : Integrable (fun z=>(W z)⁻¹^4*L.density (t,z)) (μ.prod ν):=by
    simpa only [Real.rpow_ofNat,W,μ,ν,rectangleMeasure] using hW
  let F:=fun z:ℝ×ℝ=>|S.rawPricePerspectiveMultiplier L (t,z)|^(2:ℝ)*L.density (t,z)
  have hF : AEStronglyMeasurable F (μ.prod ν):=
    (((S.rawPricePerspectiveMultiplier_measurable hg L).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const 2).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hupper : ∀ᵐ z ∂μ.prod ν,‖F z‖≤((H z.1)^4*L.density (t,z)+(W z)⁻¹^4*L.density (t,z))/2:=by
    filter_upwards [hp0] with z hz
    have hsq : ((H z.1)*(W z)⁻¹)^2≤((H z.1)^4+(W z)⁻¹^4)/2:=by
      nlinarith [sq_nonneg ((H z.1)^2-(W z)⁻¹^2)]
    have hh:=mul_le_mul_of_nonneg_right hsq hz
    have hF0 : 0≤F z:=mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hz
    rw [Real.norm_of_nonneg hF0]
    change |H z.1/W z|^(2:ℝ)*L.density (t,z)≤_
    rw [Real.rpow_two,sq_abs,div_eq_mul_inv]
    convert hh using 1 <;> ring
  have hi := ((hiH.add hiW).div_const 2).mono' hF hupper
  refine ⟨hi,?_⟩
  have hb:=integral_mono_ae hi ((hiH.add hiW).div_const 2)
    (hupper.mono (fun z hz=>(le_abs_self (F z)).trans (by simpa only [Real.norm_eq_abs,Pi.add_apply] using hz)))
  simp only [Pi.add_apply] at hb
  rw [integral_div,integral_add hiH hiW] at hb
  have hb':=hb.trans (div_le_div_of_nonneg_right (add_le_add hbH le_rfl) (by norm_num : (0:ℝ)≤2))
  simpa only [F,Real.rpow_ofNat,H,W,μ,ν,rectangleMeasure] using hb'

end ClassicalSelectedFiniteDensitySequence
end
end LSV
