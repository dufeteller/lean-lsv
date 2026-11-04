import LSV.LocalizedCrossCompensatorAlgebra

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

/-- The candidate mixed compensator is the actual sum of products of the
two predictable coefficients times increments of the driver's compensator. -/
def elementaryIntegralCrossCompensator {Ω ι : Type*} [LinearOrder ι]
    (C:ι→Ω→ℝ) (grid:ℕ→ι) (H K:ℕ→Ω→ℝ) (n:ℕ) (t:ι) (ω:Ω) : ℝ :=
  ∑k∈Finset.range n,H k ω*K k ω*(C (min t (grid (k+1))) ω-C (min t (grid k)) ω)

/-- Mixed compensator of actual elementary integrals against two drivers.
The unequal-time cross terms are martingales, proved with L² products. -/
theorem elementaryMartingaleProcess_product_compensated
    {Ω ι : Type*} [MeasurableSpace Ω] [LinearOrder ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (M N C : ι→Ω→ℝ) (hM:Martingale M ℱ μ) (hN:Martingale N ℱ μ)
    (hC:Martingale (fun t ω=>M t ω*N t ω-C t ω) ℱ μ)
    (hM2:∀t,MemLp (M t) 2 μ) (hN2:∀t,MemLp (N t) 2 μ)
    (grid:ℕ→ι) (hg:Monotone grid) (H K:ℕ→Ω→ℝ)
    (hH:∀k,StronglyMeasurable[ℱ (grid k)] (H k))
    (hK:∀k,StronglyMeasurable[ℱ (grid k)] (K k))
    (CH CK:ℝ) (hbH:∀k ω,|H k ω|≤CH) (hbK:∀k ω,|K k ω|≤CK) (n:ℕ) :
    Martingale (fun t ω=>elementaryMartingaleProcess M grid H n t ω*
      elementaryMartingaleProcess N grid K n t ω-elementaryIntegralCrossCompensator C grid H K n t ω) ℱ μ := by
  induction n with
  | zero =>
    have he : (fun t ω=>elementaryMartingaleProcess M grid H 0 t ω*
        elementaryMartingaleProcess N grid K 0 t ω-elementaryIntegralCrossCompensator C grid H K 0 t ω)=
        (fun _ _=>(0:ℝ)) := by
      funext t ω
      simp [elementaryMartingaleProcess,elementaryIntegralCrossCompensator]
    rw [he]
    exact martingale_const ℱ μ 0
  | succ n ih =>
    let I:=elementaryMartingaleProcess M grid H n
    let J:=elementaryMartingaleProcess N grid K n
    let X:=elementaryMartingaleSegment M (grid n) (grid (n+1)) (H n)
    let Y:=elementaryMartingaleSegment N (grid n) (grid (n+1)) (K n)
    have hI:=elementaryMartingaleProcess_martingale μ ℱ M hM hM2 grid hg H hH CH hbH n
    have hJ:=elementaryMartingaleProcess_martingale μ ℱ N hN hN2 grid hg K hK CK hbK n
    have hI2:=elementaryMartingaleProcess_memLp_two μ M hM2 grid H n
      (fun k _=>((hH k).mono (ℱ.le _)).aestronglyMeasurable) CH (fun k _=>hbH k)
    have hJ2:=elementaryMartingaleProcess_memLp_two μ N hN2 grid K n
      (fun k _=>((hK k).mono (ℱ.le _)).aestronglyMeasurable) CK (fun k _=>hbK k)
    have hX:=elementaryMartingaleSegment_martingale μ ℱ M hM hM2 _ _ (hg (Nat.le_succ n))
      (H n) (hH n) CH (hbH n)
    have hY:=elementaryMartingaleSegment_martingale μ ℱ N hN hN2 _ _ (hg (Nat.le_succ n))
      (K n) (hK n) CK (hbK n)
    have hxz (t:ι) (ht:t≤grid n) (ω:Ω):X t ω=0 := by
      simp [X,elementaryMartingaleSegment,min_eq_left ht,min_eq_left (ht.trans (hg (Nat.le_succ n)))]
    have hyz (t:ι) (ht:t≤grid n) (ω:Ω):Y t ω=0 := by
      simp [Y,elementaryMartingaleSegment,min_eq_left ht,min_eq_left (ht.trans (hg (Nat.le_succ n)))]
    have hX2 (t:ι):MemLp (X t) 2 μ:=memLp_two_bounded_mul μ _ _ ((hM2 _).sub (hM2 _))
      ((hH n).mono (ℱ.le _)).aestronglyMeasurable CH (hbH n)
    have hY2 (t:ι):MemLp (Y t) 2 μ:=memLp_two_bounded_mul μ _ _ ((hN2 _).sub (hN2 _))
      ((hK n).mono (ℱ.le _)).aestronglyMeasurable CK (hbK n)
    have hcross1:=martingale_mul_after_zero μ ℱ Y hY (grid n) hyz (I (grid n))
      (hI.stronglyMeasurable _) (fun t=>(hI2 _).integrable_mul (hY2 t))
    have hcross2:=martingale_mul_after_zero μ ℱ X hX (grid n) hxz (J (grid n))
      (hJ.stronglyMeasurable _) (fun t=>(hJ2 _).integrable_mul (hX2 t))
    have hlocal:=elementaryMartingaleSegment_product_compensated μ ℱ M N C hM hN hC hM2 hN2
      _ _ (hg (Nat.le_succ n)) (H n) (K n) (hH n) (hK n) CH CK (hbH n) (hbK n)
    have hh:=((ih.add hlocal).add hcross1).add hcross2
    have he : (fun t ω=>elementaryMartingaleProcess M grid H (n+1) t ω*
        elementaryMartingaleProcess N grid K (n+1) t ω-
          elementaryIntegralCrossCompensator C grid H K (n+1) t ω)=
        (((fun t ω=>I t ω*J t ω-elementaryIntegralCrossCompensator C grid H K n t ω)+
          (fun t ω=>X t ω*Y t ω-H n ω*K n ω*(C (min t (grid (n+1))) ω-C (min t (grid n)) ω)))+
          (fun t ω=>I (grid n) ω*Y t ω))+(fun t ω=>J (grid n) ω*X t ω) := by
      funext t ω
      have hprod1 : I t ω*Y t ω=I (grid n) ω*Y t ω := by
        by_cases ht:t≤grid n
        · rw [hyz t ht ω,mul_zero,mul_zero]
        · rw [show I t ω=I (grid n) ω from
            elementaryMartingaleProcess_after_terminal M grid hg H n t (le_of_not_ge ht) ω]
      have hprod2 : J t ω*X t ω=J (grid n) ω*X t ω := by
        by_cases ht:t≤grid n
        · rw [hxz t ht ω,mul_zero,mul_zero]
        · rw [show J t ω=J (grid n) ω from
            elementaryMartingaleProcess_after_terminal N grid hg K n t (le_of_not_ge ht) ω]
      simp only [elementaryMartingaleProcess,elementaryIntegralCrossCompensator,Finset.sum_range_succ,
        Pi.add_apply]
      dsimp only [I,J,X,Y] at hprod1 hprod2 ⊢
      simp only [elementaryMartingaleProcess] at hprod1 hprod2 ⊢
      nlinarith [hprod1,hprod2]
    rw [he]
    exact hh

end
end LSV
