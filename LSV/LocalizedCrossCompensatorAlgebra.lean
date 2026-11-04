import LSV.ElementaryIntegralCompensator

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace LSV
noncomputable section

/-- The mixed compensator is derived by polarization of three quadratic
martingale identities. No covariation of the eventual stochastic integrals
is assumed. -/
theorem martingale_cross_compensator_of_polarization
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N A B C : ι→Ω→ℝ)
    (hA : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hB : Martingale (fun t ω=>(N t ω)^2-B t ω) ℱ μ)
    (hS : Martingale (fun t ω=>(M t ω+N t ω)^2-(A t ω+B t ω+2*C t ω)) ℱ μ) :
    Martingale (fun t ω=>M t ω*N t ω-C t ω) ℱ μ := by
  convert (hS.sub (hA.add hB)).smul (1/2:ℝ) using 1
  funext t ω
  dsimp only [Pi.smul_apply,Pi.sub_apply,Pi.add_apply,smul_eq_mul]
  ring

/-- Conditional mixed increment identity for two square-integrable
martingales. The terms involving the unbounded past values are justified
by products of L² variables. -/
theorem martingale_cross_increment_condExp_zero
    {Ω ι : Type*} [MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N C : ι→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-C t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (s t:ι) (hst:s≤t) :
    condExp (ℱ s) μ (fun ω=>(M t ω-M s ω)*(N t ω-N s ω)-(C t ω-C s ω))=ᵐ[μ](fun _=>0) := by
  let Q:=fun t ω=>M t ω*N t ω-C t ω
  let R:=fun ω=>M t ω-M s ω
  let S:=fun ω=>N t ω-N s ω
  have hR:MemLp R 2 μ:=(hM2 t).sub (hM2 s)
  have hS:MemLp S 2 μ:=(hN2 t).sub (hN2 s)
  have hp:Integrable (fun ω=>M s ω*S ω) μ:=(hM2 s).integrable_mul hS
  have hq:Integrable (fun ω=>N s ω*R ω) μ:=(hN2 s).integrable_mul hR
  have hpz:condExp (ℱ s) μ (fun ω=>M s ω*S ω)=ᵐ[μ](fun _=>0) := by
    have hh:=condExp_mul_of_stronglyMeasurable_left (hM.stronglyMeasurable s) hp
      (hS.integrable (by norm_num))
    filter_upwards [hh,martingale_increment_condExp_zero μ ℱ N hN s t hst] with ω he hz
    change condExp (ℱ s) μ (fun ω=>M s ω*S ω) ω=M s ω*condExp (ℱ s) μ S ω at he
    rw [he,hz,mul_zero]
  have hqz:condExp (ℱ s) μ (fun ω=>N s ω*R ω)=ᵐ[μ](fun _=>0) := by
    have hh:=condExp_mul_of_stronglyMeasurable_left (hN.stronglyMeasurable s) hq
      (hR.integrable (by norm_num))
    filter_upwards [hh,martingale_increment_condExp_zero μ ℱ M hM s t hst] with ω he hz
    change condExp (ℱ s) μ (fun ω=>N s ω*R ω) ω=N s ω*condExp (ℱ s) μ R ω at he
    rw [he,hz,mul_zero]
  have hQi:Integrable (fun ω=>Q t ω-Q s ω) μ:=(hC.integrable t).sub (hC.integrable s)
  have he:(fun ω=>(M t ω-M s ω)*(N t ω-N s ω)-(C t ω-C s ω))=
      (fun ω=>(Q t ω-Q s ω)-M s ω*S ω-N s ω*R ω) := by
    funext ω; dsimp only [Q,R,S]; ring
  rw [he]
  have he1:=condExp_sub hQi hp (m:=ℱ s)
  have he2:=condExp_sub (hQi.sub hp) hq (m:=ℱ s)
  filter_upwards [he1,he2,martingale_increment_condExp_zero μ ℱ Q hC s t hst,hpz,hqz]
    with ω h1 h2 hz hp0 hq0
  change condExp (ℱ s) μ (fun ω=>(Q t ω-Q s ω)-M s ω*S ω-N s ω*R ω) ω=0
  change condExp (ℱ s) μ (fun ω=>(Q t ω-Q s ω)-M s ω*S ω-N s ω*R ω) ω=
    condExp (ℱ s) μ (fun ω=>(Q t ω-Q s ω)-M s ω*S ω) ω-
      condExp (ℱ s) μ (fun ω=>N s ω*R ω) ω at h2
  change condExp (ℱ s) μ (fun ω=>(Q t ω-Q s ω)-M s ω*S ω) ω=
    condExp (ℱ s) μ (fun ω=>Q t ω-Q s ω) ω-
      condExp (ℱ s) μ (fun ω=>M s ω*S ω) ω at h1
  rw [h2,h1,hz,hp0,hq0]
  ring

/-- The true mixed compensator of one time segment. -/
theorem martingale_segment_product_compensated
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N C : ι→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-C t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (s u:ι) (hsu:s≤u) :
    Martingale (fun t ω=>(M (min t u) ω-M (min t s) ω)*(N (min t u) ω-N (min t s) ω)-
      (C (min t u) ω-C (min t s) ω)) ℱ μ := by
  let X:=fun t ω=>M (min t u) ω-M (min t s) ω
  let Y:=fun t ω=>N (min t u) ω-N (min t s) ω
  have hX:Martingale X ℱ μ:=(martingale_deterministic_stop μ ℱ M hM u).sub
    (martingale_deterministic_stop μ ℱ M hM s)
  have hY:Martingale Y ℱ μ:=(martingale_deterministic_stop μ ℱ N hN u).sub
    (martingale_deterministic_stop μ ℱ N hN s)
  have hxz (t:ι) (ht:t≤s) (ω:Ω):X t ω=0 := by
    simp [X,min_eq_left ht,min_eq_left (ht.trans hsu)]
  have hyz (t:ι) (ht:t≤s) (ω:Ω):Y t ω=0 := by
    simp [Y,min_eq_left ht,min_eq_left (ht.trans hsu)]
  have hcross1:=martingale_mul_after_zero μ ℱ Y hY s hyz (M s) (hM.stronglyMeasurable s)
    (fun t=>(hM2 s).integrable_mul ((hN2 _).sub (hN2 _)))
  have hcross2:=martingale_mul_after_zero μ ℱ X hX s hxz (N s) (hN.stronglyMeasurable s)
    (fun t=>(hN2 s).integrable_mul ((hM2 _).sub (hM2 _)))
  have hh:=(((martingale_deterministic_stop μ ℱ _ hC u).sub
    (martingale_deterministic_stop μ ℱ _ hC s)).sub hcross1).sub hcross2
  convert hh using 1
  funext t ω
  dsimp only [Pi.sub_apply]
  by_cases ht:t≤s
  · simp [min_eq_left ht,min_eq_left (ht.trans hsu),hxz t ht ω,hyz t ht ω]
  · dsimp only [X,Y]
    rw [min_eq_right (le_of_not_ge ht)]
    ring

/-- Multiplying both segment integrands gives their actual mixed
compensator; the product multiplier is bounded and measurable at the past. -/
theorem elementaryMartingaleSegment_product_compensated
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N C : ι→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-C t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (s u:ι) (hsu:s≤u) (H K:Ω→ℝ)
    (hH:StronglyMeasurable[ℱ s] H) (hK:StronglyMeasurable[ℱ s] K)
    (CH CK:ℝ) (hbH:∀ω,|H ω|≤CH) (hbK:∀ω,|K ω|≤CK) :
    Martingale (fun t ω=>elementaryMartingaleSegment M s u H t ω*
      elementaryMartingaleSegment N s u K t ω-H ω*K ω*(C (min t u) ω-C (min t s) ω)) ℱ μ := by
  let Q:=fun t ω=>(M (min t u) ω-M (min t s) ω)*(N (min t u) ω-N (min t s) ω)-
    (C (min t u) ω-C (min t s) ω)
  have hQ:Martingale Q ℱ μ:=martingale_segment_product_compensated μ ℱ M N C hM hN hC hM2 hN2 s u hsu
  have hz (t:ι) (ht:t≤s) (ω:Ω):Q t ω=0 := by
    simp [Q,min_eq_left ht,min_eq_left (ht.trans hsu)]
  have hb (ω:Ω):‖H ω*K ω‖≤CH*CK := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hbH ω) (hbK ω) (abs_nonneg _) ((abs_nonneg _).trans (hbH ω))
  have hh:=martingale_mul_after_zero μ ℱ Q hQ s hz (fun ω=>H ω*K ω) (hH.mul hK)
    (fun t=>(hQ.integrable t).bdd_mul ((hH.mul hK).mono (ℱ.le s)).aestronglyMeasurable
      (ae_of_all _ hb))
  convert hh using 1
  funext t ω
  dsimp only [Q,elementaryMartingaleSegment]
  ring

end
end LSV
