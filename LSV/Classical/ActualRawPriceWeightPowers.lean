import LSV.Classical.ActualRawPriceWeightMoment

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- Every real moment of the auxiliary perspective multiplier follows
from higher moments of the two genuine conditional weights. It does not
use a positive torus minimum of V or a bound on the scalar density. -/
theorem actual_raw_price_weight_power_slice (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t β : ℝ) (hβ : 1≤β)
    (hp : Integrable (fun z=>L.density (t,z)) (rectangleMeasure g.initial.Lx g.initial.Ly))
    (hp0 : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,0≤L.density (t,z))
    (hm : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),
      (∫ y in Icc 0 g.initial.Ly,L.density (t,(x,y)))=g.q (t,x))
    (hH0 : ∀ᵐ x ∂volume.restrict (Icc 0 g.initial.Lx),0≤1+S.limitEntropyKField L (t,x))
    (hW0 : ∀ᵐ z ∂rectangleMeasure g.initial.Lx g.initial.Ly,0<S.actualPriceWeight L (t,z))
    (hW : Integrable (fun z=>(S.actualPriceWeight L (t,z))⁻¹^(2*β)*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly))
    (hH : Integrable (fun x=>g.q (t,x)*(1+S.limitEntropyKField L (t,x))^(2*β))
      (volume.restrict (Icc 0 g.initial.Lx))) :
    Integrable (fun z=>|S.rawPricePerspectiveMultiplier L (t,z)|^β*L.density (t,z))
      (rectangleMeasure g.initial.Lx g.initial.Ly) ∧
    (∫ z,|S.rawPricePerspectiveMultiplier L (t,z)|^β*L.density (t,z)
      ∂rectangleMeasure g.initial.Lx g.initial.Ly)≤
      ((∫ x in Icc 0 g.initial.Lx,g.q (t,x)*(1+S.limitEntropyKField L (t,x))^(2*β))+
      ∫ z,(S.actualPriceWeight L (t,z))⁻¹^(2*β)*L.density (t,z)
        ∂rectangleMeasure g.initial.Lx g.initial.Ly)/2 := by
  let μ:=volume.restrict (Icc 0 g.initial.Lx)
  let ν:=volume.restrict (Icc 0 g.initial.Ly)
  let H:=fun x=>1+S.limitEntropyKField L (t,x)
  let W:=fun z=>S.actualPriceWeight L (t,z)
  have hHm : Measurable H:=measurable_const.add (S.limitEntropyKField_slice_measurable hg L t)
  have hFm : AEStronglyMeasurable (fun z:ℝ×ℝ=>(H z.1)^(2*β)*L.density (t,z)) (μ.prod ν):=
    ((hHm.comp measurable_fst).pow_const (2*β)).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hhi : Integrable (fun x=>g.q (t,x)*(H x)^(2*β)) μ:=by
    exact hH
  have hfi : ∀ᵐ x ∂μ,Integrable (fun y=>(H x)^(2*β)*L.density (t,(x,y))) ν ∧
      (∫ y,(H x)^(2*β)*L.density (t,(x,y)) ∂ν)≤g.q (t,x)*(H x)^(2*β):=by
    filter_upwards [hp.prod_right_ae,hm] with x hpx hmx
    refine ⟨hpx.const_mul _,?_⟩
    rw [integral_const_mul,hmx,mul_comm]
  obtain ⟨hiH,hbH⟩:=integrable_nonnegative_prod_of_fibre_bound μ ν _ _ hFm
    ((hp0.and (Measure.quasiMeasurePreserving_fst.ae hH0)).mono
      (fun z hz=>mul_nonneg (Real.rpow_nonneg hz.2 _) hz.1)) hhi hfi
  have hiW : Integrable (fun z=>(W z)⁻¹^(2*β)*L.density (t,z)) (μ.prod ν):=by
    exact hW
  let F:=fun z:ℝ×ℝ=>|S.rawPricePerspectiveMultiplier L (t,z)|^β*L.density (t,z)
  have hF : AEStronglyMeasurable F (μ.prod ν):=
    (((S.rawPricePerspectiveMultiplier_measurable hg L).comp
      (measurable_const.prodMk measurable_id)).norm.pow_const β).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hupper : ∀ᵐ z ∂μ.prod ν,‖F z‖≤((H z.1)^(2*β)*L.density (t,z)+(W z)⁻¹^(2*β)*L.density (t,z))/2:=by
    filter_upwards [hp0,Measure.quasiMeasurePreserving_fst.ae hH0,hW0] with z hz hHpos hWpos
    have hH0 : 0≤H z.1:=hHpos
    have hW0 : 0≤(W z)⁻¹:=inv_nonneg.mpr hWpos.le
    have hsq : (H z.1)^β*((W z)⁻¹)^β≤((H z.1)^(2*β)+(W z)⁻¹^(2*β))/2:=by
      rw [show 2*β=β*2 by ring,Real.rpow_mul hH0,Real.rpow_mul hW0,
        Real.rpow_two,Real.rpow_two]
      nlinarith [sq_nonneg ((H z.1)^β-((W z)⁻¹)^β)]
    have hh:=mul_le_mul_of_nonneg_right hsq hz
    have hF0 : 0≤F z:=mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hz
    rw [Real.norm_of_nonneg hF0]
    change |H z.1/W z|^β*L.density (t,z)≤_
    rw [abs_of_nonneg (div_nonneg hH0 hWpos.le),div_eq_mul_inv,Real.mul_rpow hH0 hW0]
    convert hh using 1 <;> ring
  have hi := ((hiH.add hiW).div_const 2).mono' hF hupper
  refine ⟨hi,?_⟩
  have hb:=integral_mono_ae hi ((hiH.add hiW).div_const 2)
    (hupper.mono (fun z hz=>(le_abs_self (F z)).trans (by simpa only [Real.norm_eq_abs,Pi.add_apply] using hz)))
  simp only [Pi.add_apply] at hb
  rw [integral_div,integral_add hiH hiW] at hb
  have hb':=hb.trans (div_le_div_of_nonneg_right (add_le_add hbH le_rfl) (by norm_num : (0:ℝ)≤2))
  exact hb'

end ClassicalSelectedFiniteDensitySequence
end
end LSV
