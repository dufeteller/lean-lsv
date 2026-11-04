import LSV.CalibratedMass
import LSV.MollifierApproximation

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
namespace Calibration
noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Marginal L1 convergence holds for any chosen a.e. versions, not only
the literal integral representatives. -/
theorem marginal_versions_L1
    (pn : ℕ → X × Y → ℝ) (p : X × Y → ℝ) (qn : ℕ → X → ℝ) (q : X → ℝ)
    (hpn : ∀ n, Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hmn : ∀ n, (fun x => ∫ y, pn n (x,y) ∂ν) =ᵐ[μ] qn n)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (ht : Tendsto (fun n => ∫ z, |pn n z-p z| ∂μ.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |qn n x-q x| ∂μ) atTop (𝓝 0) := by
  have hh := marginal_L1_tendsto pn p hpn hp ht
  have he (n : ℕ) : (∫ x, |qn n x-q x| ∂μ) =
      ∫ x, |(∫ y, pn n (x,y) ∂ν)-(∫ y, p (x,y) ∂ν)| ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmn n,hm] with x hx hy
    change |qn n x-q x|=|(∫ y, pn n (x,y) ∂ν)-(∫ y, p (x,y) ∂ν)|
    change (∫ y, pn n (x,y) ∂ν)=qn n x at hx
    change (∫ y, p (x,y) ∂ν)=q x at hy
    rw [hx,hy]
  simpa only [← he] using hh

/-- One common subsequence is EXTRACTED for weighted density, density
marginal and weighted moment. All three limits arise from strong L1;
none of these a.e. convergence properties is an extra assumption. -/
theorem common_flux_subsequence
    (pn Vn : ℕ → X × Y → ℝ) (p V : X × Y → ℝ) (qn : ℕ → X → ℝ) (q : X → ℝ)
    (hpn : ∀ n, Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hNn : ∀ n, Integrable (fun z => Vn n z*pn n z) (μ.prod ν))
    (hN : Integrable (fun z => V z*p z) (μ.prod ν))
    (hmn : ∀ n, (fun x => ∫ y, pn n (x,y) ∂ν) =ᵐ[μ] qn n)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q)
    (hpL1 : Tendsto (fun n => ∫ z, |pn n z-p z| ∂μ.prod ν) atTop (𝓝 0))
    (hNL1 : Tendsto (fun n => ∫ z, |Vn n z*pn n z-V z*p z| ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      (∀ᵐ z ∂μ.prod ν, Tendsto (fun n => Vn (ns n) z*pn (ns n) z) atTop (𝓝 (V z*p z))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => qn (ns n) x) atTop (𝓝 (q x))) ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => moment (ν := ν) (pn (ns n)) (Vn (ns n)) x)
        atTop (𝓝 (moment (ν := ν) p V x))) := by
  have hqn (n : ℕ) : Integrable (qn n) μ := (hpn n).integral_prod_left.congr (hmn n)
  have hq : Integrable q μ := hp.integral_prod_left.congr hm
  have hAn (n : ℕ) : Integrable (moment (ν := ν) (pn n) (Vn n)) μ := (hNn n).integral_prod_left
  have hA : Integrable (moment (ν := ν) p V) μ := hN.integral_prod_left
  have hqL1 := marginal_versions_L1 pn p qn q hpn hp hmn hm hpL1
  have hAL1 := marginal_L1_tendsto (fun n z => Vn n z*pn n z) (fun z => V z*p z) hNn hN hNL1
  obtain ⟨n1,hn1,hNa⟩ := exists_subsequence_ae_of_L1 (fun n z => Vn n z*pn n z)
    (fun z => V z*p z) hNn hN hNL1
  obtain ⟨n2,hn2,hqa⟩ := exists_subsequence_ae_of_L1 (fun n x => qn (n1 n) x) q
    (fun n => hqn (n1 n)) hq (hqL1.comp hn1.tendsto_atTop)
  obtain ⟨n3,hn3,hAa⟩ := exists_subsequence_ae_of_L1
    (fun n x => moment (ν := ν) (pn (n1 (n2 n))) (Vn (n1 (n2 n))) x)
    (moment (ν := ν) p V) (fun n => hAn (n1 (n2 n))) hA
    (hAL1.comp (hn1.tendsto_atTop.comp hn2.tendsto_atTop))
  refine ⟨fun n => n1 (n2 (n3 n)),hn1.comp (hn2.comp hn3),?_,?_,hAa⟩
  · exact hNa.mono (fun z hz => hz.comp (hn2.tendsto_atTop.comp hn3.tendsto_atTop))
  · exact hqa.mono (fun x hx => hx.comp hn3.tendsto_atTop)

set_option maxHeartbeats 1200000 in
/-- Nonlinear calibrated flux convergence along a DERIVED common
subsequence. Approximate marginals may vanish (zero-extended tori).
Conservation of mass upgrades the actual quotient's a.e. convergence to L1.
There is no uniform variance or conditional-denominator lower bound. -/
theorem exists_flux_L1_subsequence
    (pn Vn : ℕ → X × Y → ℝ) (p V : X × Y → ℝ) (qn : ℕ → X → ℝ) (q : X → ℝ)
    (hpn : ∀ n, Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n, ∀ᵐ z ∂μ.prod ν, 0 ≤ pn n z) (hp0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z)
    (hVn : ∀ n, ∀ᵐ z ∂μ.prod ν, pn n z ≠ 0 → 0 < Vn n z)
    (hV : ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → 0 < V z)
    (hNn : ∀ n, Integrable (fun z => Vn n z*pn n z) (μ.prod ν))
    (hN : Integrable (fun z => V z*p z) (μ.prod ν))
    (hmn : ∀ n, (fun x => ∫ y, pn n (x,y) ∂ν) =ᵐ[μ] qn n)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hpL1 : Tendsto (fun n => ∫ z, |pn n z-p z| ∂μ.prod ν) atTop (𝓝 0))
    (hNL1 : Tendsto (fun n => ∫ z, |Vn n z*pn n z-V z*p z| ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      Tendsto (fun n => ∫ z, |flux (ν := ν) (pn (ns n)) (Vn (ns n)) (qn (ns n)) z-
        flux (ν := ν) p V q z| ∂μ.prod ν) atTop (𝓝 0) := by
  obtain ⟨ns,hns,hNa,hqa,hAa⟩ := common_flux_subsequence pn Vn p V qn q hpn hp hNn hN hmn hm hpL1 hNL1
  have hFn (n : ℕ) := integrable_flux_nonnegative_marginal (pn n) (Vn n) (qn n)
    (hpn n) (hpn0 n) (hVn n) (hNn n) (hmn n)
  have hF := integrable_flux_nonnegative_marginal p V q hp hp0 hV hN hm
  have hMpos := conditional_moment_positive p V q hp0 hV hN hm hq
  have hMposLift : ∀ᵐ z ∂μ.prod ν, 0 < conditionalMoment (ν := ν) p V q z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hMpos
  have hqposLift : ∀ᵐ z ∂μ.prod ν, 0 < q z.1 := Measure.quasiMeasurePreserving_fst.ae hq
  have hqaLift : ∀ᵐ z ∂μ.prod ν, Tendsto (fun n => qn (ns n) z.1) atTop (𝓝 (q z.1)) :=
    Measure.quasiMeasurePreserving_fst.ae hqa
  have hAaLift : ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun n => moment (ν := ν) (pn (ns n)) (Vn (ns n)) z.1)
        atTop (𝓝 (moment (ν := ν) p V z.1)) := Measure.quasiMeasurePreserving_fst.ae hAa
  have hFa : ∀ᵐ z ∂μ.prod ν,
      Tendsto (fun n => flux (ν := ν) (pn (ns n)) (Vn (ns n)) (qn (ns n)) z)
        atTop (𝓝 (flux (ν := ν) p V q z)) := by
    filter_upwards [hNa,hqaLift,hAaLift,hqposLift,hMposLift] with z hz hqz hAz hqpos hMposz
    exact hz.div (hAz.div hqz (ne_of_gt hqpos)) (ne_of_gt hMposz)
  have hpmass : Tendsto (fun n => ∫ z, pn n z ∂μ.prod ν) atTop (𝓝 (∫ z, p z ∂μ.prod ν)) := by
    have hh := l1_test_integral_tendsto pn p (fun _ => (1 : ℝ)) 1 hpn hp
      aestronglyMeasurable_const zero_le_one (ae_of_all _ (fun _ => by norm_num)) hpL1
    simpa only [mul_one] using hh
  have hFmass : Tendsto (fun n => ∫ z, flux (ν := ν) (pn (ns n)) (Vn (ns n)) (qn (ns n)) z ∂μ.prod ν)
      atTop (𝓝 (∫ z, flux (ν := ν) p V q z ∂μ.prod ν)) := by
    simp_rw [(hFn _).2.2.2,hF.2.2.2]
    exact hpmass.comp hns.tendsto_atTop
  exact ⟨ns,hns,nonnegative_L1_of_mass_convergence
    (fun n => flux (ν := ν) (pn (ns n)) (Vn (ns n)) (qn (ns n))) (flux (ν := ν) p V q)
    (fun n => (hFn (ns n)).1) hF.1 (fun n => (hFn (ns n)).2.2.1) hF.2.2.1 hFa hFmass⟩

/-- ENTIRE-SEQUENCE strong convergence of the actual calibrated flux follows
from the two linear L1 convergences. The common a.e. subsequences are proved,
then removed by the subsequence criterion. This works on a space-time product
space and tolerates the vanishing exterior marginal of expanding tori. -/
theorem flux_L1_tendsto
    (pn Vn : ℕ → X × Y → ℝ) (p V : X × Y → ℝ) (qn : ℕ → X → ℝ) (q : X → ℝ)
    (hpn : ∀ n, Integrable (pn n) (μ.prod ν)) (hp : Integrable p (μ.prod ν))
    (hpn0 : ∀ n, ∀ᵐ z ∂μ.prod ν, 0 ≤ pn n z) (hp0 : ∀ᵐ z ∂μ.prod ν, 0 ≤ p z)
    (hVn : ∀ n, ∀ᵐ z ∂μ.prod ν, pn n z ≠ 0 → 0 < Vn n z)
    (hV : ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → 0 < V z)
    (hNn : ∀ n, Integrable (fun z => Vn n z*pn n z) (μ.prod ν))
    (hN : Integrable (fun z => V z*p z) (μ.prod ν))
    (hmn : ∀ n, (fun x => ∫ y, pn n (x,y) ∂ν) =ᵐ[μ] qn n)
    (hm : (fun x => ∫ y, p (x,y) ∂ν) =ᵐ[μ] q) (hq : ∀ᵐ x ∂μ, 0 < q x)
    (hpL1 : Tendsto (fun n => ∫ z, |pn n z-p z| ∂μ.prod ν) atTop (𝓝 0))
    (hNL1 : Tendsto (fun n => ∫ z, |Vn n z*pn n z-V z*p z| ∂μ.prod ν) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, |flux (ν := ν) (pn n) (Vn n) (qn n) z-
      flux (ν := ν) p V q z| ∂μ.prod ν) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,ht⟩ := exists_flux_L1_subsequence (fun n => pn (ns n)) (fun n => Vn (ns n))
    p V (fun n => qn (ns n)) q (fun n => hpn (ns n)) hp (fun n => hpn0 (ns n)) hp0
    (fun n => hVn (ns n)) hV (fun n => hNn (ns n)) hN (fun n => hmn (ns n)) hm hq
    (hpL1.comp hns) (hNL1.comp hns)
  exact ⟨ms,ht⟩
end
end Calibration
end LSV
