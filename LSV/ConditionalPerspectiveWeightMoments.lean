import LSV.ConditionalPerspectiveWeightConvergence

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
namespace Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Every available perspective moment passes to the same limiting
 density. The internal extraction only proves a property of that density;
 no new limiting density or extra moment is introduced. -/
theorem perspectiveWeight_moment_bound
    (pn Vn : ℕ→X×Y→ℝ) (p V : X×Y→ℝ) (β C : ℝ) (hβ : 0≤β)
    (hpn : ∀ n,Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n,∀ᵐ z ∂μ.prod ν,0≤pn n z)
    (hVm : AEStronglyMeasurable V (μ.prod ν))
    (hV0 : ∀ᵐ z ∂μ.prod ν,0<V z)
    (hVni : ∀ n,Integrable (fun z=>Vn n z*pn n z) (μ.prod ν))
    (hVi : Integrable (fun z=>V z*p z) (μ.prod ν))
    (hIni : ∀ n,Integrable (fun z=>(Vn n z)⁻¹*pn n z) (μ.prod ν))
    (hIi : Integrable (fun z=>(V z)⁻¹*p z) (μ.prod ν))
    (hq : ∀ᵐ x ∂μ,0<∫ y,p (x,y) ∂ν)
    (hpae : ∀ᵐ z ∂μ.prod ν,Tendsto (fun n=>pn n z) atTop (𝓝 (p z)))
    (hVae : ∀ᵐ z ∂μ.prod ν,Tendsto (fun n=>Vn n z) atTop (𝓝 (V z)))
    (hpt : Tendsto (fun n=>∫ z,|pn n z-p z| ∂μ.prod ν) atTop (𝓝 0))
    (hVt : Tendsto (fun n=>∫ z,|Vn n z*pn n z-V z*p z| ∂μ.prod ν) atTop (𝓝 0))
    (hIt : Tendsto (fun n=>∫ z,|(Vn n z)⁻¹*pn n z-(V z)⁻¹*p z| ∂μ.prod ν) atTop (𝓝 0))
    (hci : ∀ n,Integrable (fun z=>|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^β*pn n z) (μ.prod ν))
    (hcb : ∀ n,(∫ z,|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^β*pn n z ∂μ.prod ν)≤C) :
    Integrable (fun z=>|perspectiveWeight (ν := ν) p V z|^β*p z) (μ.prod ν) ∧
      (∫ z,|perspectiveWeight (ν := ν) p V z|^β*p z ∂μ.prod ν)≤C := by
  let qn:=fun n x=>∫ y,pn n (x,y) ∂ν
  let q:=fun x=>∫ y,p (x,y) ∂ν
  let An:=fun n x=>∫ y,Vn n (x,y)*pn n (x,y) ∂ν
  let A:=fun x=>∫ y,V (x,y)*p (x,y) ∂ν
  let Bn:=fun n x=>∫ y,(Vn n (x,y))⁻¹*pn n (x,y) ∂ν
  let B:=fun x=>∫ y,(V (x,y))⁻¹*p (x,y) ∂ν
  have hqt:=marginal_L1_tendsto pn p hpn hp hpt
  have hAt:=marginal_L1_tendsto (fun n z=>Vn n z*pn n z) (fun z=>V z*p z) hVni hVi hVt
  have hBt:=marginal_L1_tendsto (fun n z=>(Vn n z)⁻¹*pn n z) (fun z=>(V z)⁻¹*p z) hIni hIi hIt
  obtain ⟨n1,hn1,hqa⟩:=exists_subsequence_ae_of_L1 qn q
    (fun n=>(hpn n).integral_prod_left) hp.integral_prod_left hqt
  obtain ⟨n2,hn2,hAa⟩:=exists_subsequence_ae_of_L1 (fun n=>An (n1 n)) A
    (fun n=>(hVni (n1 n)).integral_prod_left) hVi.integral_prod_left
    (hAt.comp hn1.tendsto_atTop)
  obtain ⟨n3,hn3,hBa⟩:=exists_subsequence_ae_of_L1 (fun n=>Bn (n1 (n2 n))) B
    (fun n=>(hIni (n1 (n2 n))).integral_prod_left) hIi.integral_prod_left
    (hBt.comp (hn1.tendsto_atTop.comp hn2.tendsto_atTop))
  let ns:=fun n=>n1 (n2 (n3 n))
  have hns : StrictMono ns:=hn1.comp (hn2.comp hn3)
  have hqaa : ∀ᵐ x ∂μ,Tendsto (fun n=>qn (ns n) x) atTop (𝓝 (q x)) :=
    hqa.mono (fun x hx=>hx.comp (hn2.tendsto_atTop.comp hn3.tendsto_atTop))
  have hAaa : ∀ᵐ x ∂μ,Tendsto (fun n=>An (ns n) x) atTop (𝓝 (A x)) :=
    hAa.mono (fun x hx=>hx.comp hn3.tendsto_atTop)
  have hwa : ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun n=>perspectiveWeight (ν := ν) (pn (ns n)) (Vn (ns n)) z)
        atTop (𝓝 (perspectiveWeight (ν := ν) p V z)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hqaa,
      Measure.quasiMeasurePreserving_fst.ae hAaa,
      Measure.quasiMeasurePreserving_fst.ae hBa,
      Measure.quasiMeasurePreserving_fst.ae hq,hV0,hVae] with z hqz hAz hBz hqp hVp hVz
    exact (((hAz.div hqz (ne_of_gt hqp)).pow 2).mul
      (hBz.div hqz (ne_of_gt hqp))).div (hVz.comp hns.tendsto_atTop) (ne_of_gt hVp)

  have hp0 : ∀ᵐ z ∂μ.prod ν,0≤p z := by
    filter_upwards [ae_all_iff.mpr hpn0,hpae] with z hz ht
    exact ge_of_tendsto ht (Eventually.of_forall hz)
  have hwm:=perspectiveWeight_aestronglyMeasurable p V hp hVm hVi hIi
  have hlm : AEStronglyMeasurable (fun z=>|perspectiveWeight (ν := ν) p V z|^β*p z)
      (μ.prod ν) :=
    ((continuous_abs.rpow_const (fun _=>Or.inr hβ)).comp_aestronglyMeasurable hwm).mul hp.aestronglyMeasurable
  have hmt : ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun n=>|perspectiveWeight (ν := ν) (pn (ns n)) (Vn (ns n)) z|^β*pn (ns n) z)
        atTop (𝓝 (|perspectiveWeight (ν := ν) p V z|^β*p z)) := by
    filter_upwards [hwa,hpae] with z hw hpz
    exact (hw.abs.rpow_const (Or.inr hβ)).mul (hpz.comp hns.tendsto_atTop)
  exact nonnegative_fatou_bound
    (fun n z=>|perspectiveWeight (ν := ν) (pn (ns n)) (Vn (ns n)) z|^β*pn (ns n) z)
    (fun z=>|perspectiveWeight (ν := ν) p V z|^β*p z) C
    (fun n=>hci (ns n)) hlm
    (fun n=>(hpn0 (ns n)).mono (fun z hz=>mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hz))
    (hp0.mono (fun z hz=>mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hz))
    (fun n=>hcb (ns n)) hmt

end
end Calibration
end LSV
