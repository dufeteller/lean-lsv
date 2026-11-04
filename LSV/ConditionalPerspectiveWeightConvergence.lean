import LSV.CalibratedFluxConvergence
import LSV.WeightedProducts

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
namespace Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- The raw-price perspective weight divided by p. This is
M² E[V⁻¹|x]/V=(1+K)/w. It is used only where its moment budget is proved. -/
def perspectiveWeight (p V : X×Y→ℝ) (z : X×Y) : ℝ :=
  ((∫ y,V (z.1,y)*p (z.1,y) ∂ν)/(∫ y,p (z.1,y) ∂ν))^2*
    ((∫ y,(V (z.1,y))⁻¹*p (z.1,y) ∂ν)/(∫ y,p (z.1,y) ∂ν))/V z

theorem perspectiveWeight_aestronglyMeasurable (p V : X×Y→ℝ)
    (hp : Integrable p (μ.prod ν)) (hV : AEStronglyMeasurable V (μ.prod ν))
    (hVp : Integrable (fun z=>V z*p z) (μ.prod ν))
    (hIp : Integrable (fun z=>(V z)⁻¹*p z) (μ.prod ν)) :
    AEStronglyMeasurable (perspectiveWeight (ν := ν) p V) (μ.prod ν) := by
  have hq:=hp.integral_prod_left.aestronglyMeasurable.comp_fst (ν := ν)
  have hA:=hVp.integral_prod_left.aestronglyMeasurable.comp_fst (ν := ν)
  have hB:=hIp.integral_prod_left.aestronglyMeasurable.comp_fst (ν := ν)
  exact ae_real_div (((ae_real_div hA hq).pow 2).mul (ae_real_div hB hq)) hV

/-- A common subsubsequence of q, int Vp and int V⁻¹p is extracted from
their actual L1 limits. The perspective-weight limit uses no convergence
assumption on a conditional moment or on the scalar score. -/
theorem exists_perspectiveWeight_L1_subsequence
    (pn Vn : ℕ→X×Y→ℝ) (p V : X×Y→ℝ) (C : ℝ)
    (hpn : ∀ n,Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n,∀ᵐ z ∂μ.prod ν,0≤pn n z)
    (hVnm : ∀ n,AEStronglyMeasurable (Vn n) (μ.prod ν))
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
    (hci : ∀ n,Integrable (fun z=>|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^(2:ℝ)*pn n z) (μ.prod ν))
    (hcb : ∀ n,(∫ z,|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^(2:ℝ)*pn n z ∂μ.prod ν)≤C) :
    ∃ ns : ℕ→ℕ,StrictMono ns ∧
      Integrable (fun z=>perspectiveWeight (ν := ν) p V z*p z) (μ.prod ν) ∧
      Tendsto (fun n=>∫ z,
        |perspectiveWeight (ν := ν) (pn (ns n)) (Vn (ns n)) z*pn (ns n) z-
          perspectiveWeight (ν := ν) p V z*p z| ∂μ.prod ν) atTop (𝓝 0) := by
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
  have hw:=weighted_products_L1 (fun n=>pn (ns n))
    (fun n=>perspectiveWeight (ν := ν) (pn (ns n)) (Vn (ns n))) p
    (perspectiveWeight (ν := ν) p V) 2 C (by norm_num)
    (fun n=>hpn (ns n)) hp
    (fun n=>perspectiveWeight_aestronglyMeasurable _ _ (hpn (ns n)) (hVnm (ns n))
      (hVni (ns n)) (hIni (ns n)))
    (perspectiveWeight_aestronglyMeasurable _ _ hp hVm hVi hIi)
    (fun n=>hpn0 (ns n)) (hpae.mono (fun z hz=>hz.comp hns.tendsto_atTop))
    hwa (fun n=>hci (ns n)) (fun n=>hcb (ns n)) (hpt.comp hns.tendsto_atTop)
  exact ⟨ns,hns,hw.1,hw.2⟩

/-- The subsubsequence criterion yields the weight limit for the entire
already chosen density sequence. Its quadratic moment is an explicit
intermediate premise, to be derived from conditional budgets in applications. -/
theorem perspectiveWeight_L1_tendsto
    (pn Vn : ℕ→X×Y→ℝ) (p V : X×Y→ℝ) (C : ℝ)
    (hpn : ∀ n,Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n,∀ᵐ z ∂μ.prod ν,0≤pn n z)
    (hVnm : ∀ n,AEStronglyMeasurable (Vn n) (μ.prod ν))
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
    (hci : ∀ n,Integrable (fun z=>|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^(2:ℝ)*pn n z) (μ.prod ν))
    (hcb : ∀ n,(∫ z,|perspectiveWeight (ν := ν) (pn n) (Vn n) z|^(2:ℝ)*pn n z ∂μ.prod ν)≤C) :
    Integrable (fun z=>perspectiveWeight (ν := ν) p V z*p z) (μ.prod ν) ∧
    Tendsto (fun n=>∫ z,
      |perspectiveWeight (ν := ν) (pn n) (Vn n) z*pn n z-
        perspectiveWeight (ν := ν) p V z*p z| ∂μ.prod ν) atTop (𝓝 0) := by
  obtain ⟨_,_,hi,_⟩:=exists_perspectiveWeight_L1_subsequence pn Vn p V C hpn hp hpn0
    hVnm hVm hV0 hVni hVi hIni hIi hq hpae hVae hpt hVt hIt hci hcb
  refine ⟨hi,?_⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,_,_,ht⟩:=exists_perspectiveWeight_L1_subsequence (fun n=>pn (ns n))
    (fun n=>Vn (ns n)) p V C (fun n=>hpn (ns n)) hp (fun n=>hpn0 (ns n))
    (fun n=>hVnm (ns n)) hVm hV0 (fun n=>hVni (ns n)) hVi (fun n=>hIni (ns n)) hIi hq
    (hpae.mono (fun z hz=>hz.comp hns)) (hVae.mono (fun z hz=>hz.comp hns))
    (hpt.comp hns) (hVt.comp hns) (hIt.comp hns) (fun n=>hci (ns n)) (fun n=>hcb (ns n))
  exact ⟨ms,ht⟩

end
end Calibration
end LSV
