import LSV.LocalizedFourthMomentPartitionBound
import LSV.LocalizedBoundedUnitClockStops
import LSV.DoobL2Continuous

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- A continuous martingale with compensator increments bounded by elapsed
time has the fourth-increment budget, without a bound on the martingale.
Level stops are constructed and removed by Fatou, not by a moment premise. -/
theorem continuous_lipschitz_clock_fourth_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hc : ∀ω, Continuous (M · ω)) (hAc : ∀ω, Continuous (A · ω))
    (h0 : ∀ω, M ⊥ ω=0)
    (hA : ∀ω, ∀s t:Icc (0:ℝ) d.T, s≤t → A t ω-A s ω≤t.1-s.1)
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
      (∫ω, (M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
  let σ := fun n:ℕ => continuousLevelStop M hc (n+1:ℝ)
  have hσ (n:ℕ) : IsStoppingTime ℱ (fun ω=>(σ n ω:WithTop (Icc (0:ℝ) d.T))) :=
    continuousLevelStop_isStoppingTime ℱ M hc hM.stronglyAdapted (n+1:ℝ)
  let S := fun n (u:Icc (0:ℝ) d.T) ω => M (min u (σ n ω)) ω
  have hSM (n:ℕ) : Martingale (S n) ℱ μ :=
    d.continuous_martingale_stopped hT μ ℱ M hM hc (σ n) (hσ n)
  have hSQ (n:ℕ) : Martingale
      (fun u ω=>(S n u ω)^2-A (min u (σ n ω)) ω) ℱ μ :=
    d.continuous_martingale_stopped hT μ ℱ _ hQ
      (fun ω=>((hc ω).pow 2).sub (hAc ω)) (σ n) (hσ n)
  have hbound (n:ℕ) : ∀ω u, |S n u ω|≤(n+1:ℝ) := by
    intro ω u
    apply continuousLevelStop_bound M hc _ (by positivity) ω _ u
    rw [h0 ω,abs_zero]
    positivity
  have hfour (n:ℕ) : Integrable (fun ω=>(S n t ω-S n s ω)^4) μ ∧
      (∫ω, (S n t ω-S n s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
    apply bounded_continuous_martingale_fourth_bound d.T μ ℱ (S n)
      (fun u ω=>A (min u (σ n ω)) ω) (hSM n) (hSQ n) ?_
      (ae_of_all _ (fun ω=>(hc ω).comp (continuous_id.min continuous_const)))
      (n+1:ℝ) (by positivity) (ae_of_all _ (hbound n)) s t hst
    intro u v huv
    apply ae_of_all
    intro ω
    apply (hA ω (min u (σ n ω)) (min v (σ n ω)) (min_le_min_right _ huv)).trans
    change min v.1 (σ n ω).1-min u.1 (σ n ω).1≤v.1-u.1
    by_cases hv : v.1≤(σ n ω).1
    · rw [min_eq_left hv,min_eq_left ((show u.1≤v.1 from huv).trans hv)]
    · rw [min_eq_right (le_of_not_ge hv)]
      by_cases hu : u.1≤(σ n ω).1
      · rw [min_eq_left hu]
        linarith
      · rw [min_eq_right (le_of_not_ge hu),sub_self]
        exact sub_nonneg.mpr huv
  apply nonnegative_integral_budget_of_ae_tendsto μ
    (fun n ω=>(S n t ω-S n s ω)^4) (fun ω=>(M t ω-M s ω)^4)
    (8*(t.1-s.1)^2) (by positivity) (fun n=>(hfour n).1)
    (fun _ _=>by positivity) (fun n=>(hfour n).2)
    (((hM.integrable t).aestronglyMeasurable.sub (hM.integrable s).aestronglyMeasurable).pow 4)
    (fun _=>by positivity)
  apply ae_of_all
  intro ω
  obtain ⟨N,hN⟩ := continuousLevelStop_exhausts M hc ω
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : σ n ω=⊤ := hN n hn
  simp only [S,he,min_eq_left (show t≤⊤ from le_top),min_eq_left (show s≤⊤ from le_top)]

/-- The fourth-moment estimate only needs an almost surely zero initial
value. A single adapted null-set repair supplies the everywhere-zero version. -/
theorem continuous_lipschitz_clock_fourth_bound_ae_zero
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hc : ∀ω, Continuous (M · ω)) (hAc : ∀ω, Continuous (A · ω))
    (h0 : M ⊥=ᵐ[μ]0)
    (hA : ∀ω, ∀s t:Icc (0:ℝ) d.T, s≤t → A t ω-A s ω≤t.1-s.1)
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
      (∫ω, (M t ω-M s ω)^4 ∂μ)≤8*(t.1-s.1)^2 := by
  let Z := initialZeroVersion M
  have he := initialZeroVersion_ae_eq μ M h0
  have hAa : StronglyAdapted ℱ A := by
    intro u
    convert ((hM.stronglyAdapted u).pow 2).sub (hQ.stronglyAdapted u) using 1
    funext ω
    dsimp only [Pi.sub_apply,Pi.pow_apply]
    ring
  have hZQ : Martingale (fun u ω=>(Z u ω)^2-A u ω) ℱ μ := by
    apply hQ.congr (fun u=>((initialZeroVersion_adapted ℱ M hM.stronglyAdapted u).pow 2).sub (hAa u))
    intro u
    exact he.mono (fun ω h=>by dsimp only [Pi.sub_apply,Pi.pow_apply]; rw [h u])
  obtain ⟨hi,hb⟩ := d.continuous_lipschitz_clock_fourth_bound hT μ ℱ Z A
    (initialZeroVersion_martingale μ ℱ M hM h0) hZQ
    (initialZeroVersion_continuous M hc) hAc (initialZeroVersion_initial M) hA s t hst
  have he4 : (fun ω=>(Z t ω-Z s ω)^4)=ᵐ[μ](fun ω=>(M t ω-M s ω)^4) :=
    he.mono (fun ω h=>by dsimp only [Z]; rw [h t,h s])
  exact ⟨hi.congr he4,(integral_congr_ae he4).symm.trans_le hb⟩

/-- Scaling gives a deterministic compensator speed L² and a fourth-moment
budget independent of bounds on the martingale itself. -/
theorem continuous_bounded_speed_clock_fourth_bound
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T) [Fact ((0:ℝ)≤d.T)]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration (Icc (0:ℝ) d.T) (inferInstance : MeasurableSpace Ω))
    (M A : Icc (0:ℝ) d.T → Ω → ℝ) (hM : Martingale M ℱ μ)
    (hQ : Martingale (fun t ω=>(M t ω)^2-A t ω) ℱ μ)
    (hc : ∀ω, Continuous (M · ω)) (hAc : ∀ω, Continuous (A · ω))
    (h0 : M ⊥=ᵐ[μ]0) (L : ℝ) (hL : 0<L)
    (hA : ∀ω, ∀s t:Icc (0:ℝ) d.T, s≤t → A t ω-A s ω≤L^2*(t.1-s.1))
    (s t : Icc (0:ℝ) d.T) (hst : s≤t) :
    Integrable (fun ω=>(M t ω-M s ω)^4) μ ∧
      (∫ω, (M t ω-M s ω)^4 ∂μ)≤8*L^4*(t.1-s.1)^2 := by
  let N := fun u ω => L⁻¹*M u ω
  let Q := fun u ω => (L⁻¹)^2*A u ω
  have hNM : Martingale N ℱ μ := by
    convert hM.smul L⁻¹ using 1
  have hNQ : Martingale (fun u ω=>(N u ω)^2-Q u ω) ℱ μ := by
    convert hQ.smul ((L⁻¹)^2) using 1
    funext u ω
    dsimp only [N,Q,Pi.smul_apply,smul_eq_mul]
    ring
  have hcancel : (L⁻¹)^2*L^2=1 := by field_simp
  have hQA : ∀ω, ∀u v:Icc (0:ℝ) d.T, u≤v → Q v ω-Q u ω≤v.1-u.1 := by
    intro ω u v huv
    calc
      Q v ω-Q u ω = (L⁻¹)^2*(A v ω-A u ω) := by dsimp [Q]; ring
      _ ≤ (L⁻¹)^2*(L^2*(v.1-u.1)) :=
        mul_le_mul_of_nonneg_left (hA ω u v huv) (sq_nonneg _)
      _ = v.1-u.1 := by rw [←mul_assoc,hcancel,one_mul]
  obtain ⟨hi,hb⟩ := d.continuous_lipschitz_clock_fourth_bound_ae_zero hT μ ℱ N Q hNM hNQ
    (fun ω=>(hc ω).const_mul _) (fun ω=>(hAc ω).const_mul _)
    (h0.mono (fun ω h=>by dsimp only [N]; rw [h]; simp)) hQA s t hst
  have hid (ω) : (M t ω-M s ω)^4=L^4*(N t ω-N s ω)^4 := by
    have hh : L*(N t ω-N s ω)=M t ω-M s ω := by
      dsimp [N]
      field_simp
    rw [←hh,mul_pow]
  have hi' : Integrable (fun ω=>(M t ω-M s ω)^4) μ :=
    (hi.const_mul (L^4)).congr (ae_of_all _ (fun ω=>(hid ω).symm))
  refine ⟨hi',?_⟩
  calc
    (∫ω,(M t ω-M s ω)^4 ∂μ) = L^4*(∫ω,(N t ω-N s ω)^4 ∂μ) := by
      simp_rw [hid]
      rw [integral_const_mul]
    _ ≤ L^4*(8*(t.1-s.1)^2) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = 8*L^4*(t.1-s.1)^2 := by ring

end OriginalLSVCoefficientValues
end
end LSV
