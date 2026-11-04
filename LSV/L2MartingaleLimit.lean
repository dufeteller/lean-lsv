import LSV.L2IntegralCompletion
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Conditional expectation as a continuous operator into the original L2
space, retaining its measurable representative only when needed. -/
def realL2ConditionalProjection {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) (hm : m≤m₀) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (lpMeas ℝ ℝ m 2 μ).subtypeL.comp (condExpL2 ℝ ℝ hm)

theorem realL2ConditionalProjection_ae {Ω : Type*} (m : MeasurableSpace Ω) [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m≤m₀)
    (X : Lp ℝ 2 μ) : (realL2ConditionalProjection m μ hm X : Ω → ℝ)=ᵐ[μ] condExp m μ X := by
  have h := (Lp.memLp X).condExpL2_ae_eq_condExp (𝕜:=ℝ) hm
  rw [Lp.toLp_coeFn] at h
  exact h

theorem martingale_L2_projection_identity {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : Martingale X ℱ μ) (hX2 : ∀ t, MemLp (X t) 2 μ)
    (s t : ι) (hst : s≤t) :
    realL2ConditionalProjection (ℱ s) μ (ℱ.le s) ((hX2 t).toLp (X t))=(hX2 s).toLp (X s) := by
  apply Lp.ext
  exact (realL2ConditionalProjection_ae _ μ (ℱ.le s) _).trans
    ((condExp_congr_ae (hX2 t).coeFn_toLp).trans
      ((hX.condExp_ae_eq hst).trans (hX2 s).coeFn_toLp.symm))

/-- Pointwise-in-time L2 limits of actual martingales have an adapted
martingale representative. Adaptation of a chosen Lp representative is
not assumed: conditional expectation constructs the representative. No
claim of path continuity is made by this lemma. -/
theorem martingale_representative_of_L2_limit {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀ n, Martingale (X n) ℱ μ)
    (hX2 : ∀ n t, MemLp (X n t) 2 μ) (Y : ι → Lp ℝ 2 μ)
    (hlim : ∀ t, Tendsto (fun n => (hX2 n t).toLp (X n t)) atTop (𝓝 (Y t))) :
    ∃ I : ι → Ω → ℝ, Martingale I ℱ μ ∧
      (∀ t, I t=ᵐ[μ] (Y t : Ω → ℝ)) ∧
      (∀ t, MemLp (I t) 2 μ) ∧
      (∀ t, Tendsto (fun n => ∫ ω, (X n t ω-I t ω)^2 ∂μ) atTop (𝓝 0)) := by
  have hp (s t : ι) (hst : s≤t) : realL2ConditionalProjection (ℱ s) μ (ℱ.le s) (Y t)=Y s := by
    have h := (realL2ConditionalProjection (ℱ s) μ (ℱ.le s)).continuous.tendsto (Y t) |>.comp (hlim t)
    have he (n : ℕ) := martingale_L2_projection_identity μ ℱ (X n) (hX n) (hX2 n) s t hst
    have heq : (fun n => realL2ConditionalProjection (ℱ s) μ (ℱ.le s) ((hX2 n t).toLp (X n t)))=
        (fun n => (hX2 n s).toLp (X n s)) := funext he
    simp only [Function.comp_def] at h
    rw [heq] at h
    exact tendsto_nhds_unique h (hlim s)
  let I := fun t => condExp (ℱ t) μ (Y t)
  have hae (t : ι) : I t=ᵐ[μ] (Y t : Ω → ℝ) := by
    have h := realL2ConditionalProjection_ae (ℱ t) μ (ℱ.le t) (Y t)
    rw [hp t t le_rfl] at h
    exact h.symm
  have hI : Martingale I ℱ μ := by
    refine ⟨fun _ => stronglyMeasurable_condExp,?_⟩
    intro s t hst
    refine (condExp_congr_ae (hae t)).trans ?_
    have h := realL2ConditionalProjection_ae (ℱ s) μ (ℱ.le s) (Y t)
    rw [hp s t hst] at h
    exact h.symm.trans (hae s).symm
  refine ⟨I,hI,hae,fun t => (Lp.memLp (Y t)).ae_eq (hae t).symm,?_⟩
  intro t
  have he (n : ℕ) : (∫ ω, (X n t ω-I t ω)^2 ∂μ)=dist ((hX2 n t).toLp (X n t)) (Y t)^2 := by
    rw [realL2_dist_sq]
    apply integral_congr_ae
    filter_upwards [(hX2 n t).coeFn_toLp,hae t] with ω hx hi
    rw [hx,hi]
  simp_rw [he]
  simpa using ((hlim t).dist (tendsto_const_nhds : Tendsto (fun _ : ℕ => Y t) atTop (𝓝 (Y t)))).pow 2

/-- A terminal L2 limit determines the limit at every earlier time by
conditional expectation. No separate timewise convergence assumption is
needed. This constructs an adapted martingale, not yet a continuous version. -/
theorem martingale_limit_of_terminal_L2_limit {Ω ι : Type*} [MeasurableSpace Ω]
    [Preorder ι] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ℕ → ι → Ω → ℝ) (hX : ∀ n, Martingale (X n) ℱ μ)
    (hX2 : ∀ n t, MemLp (X n t) 2 μ)
    (tend : ι) (htend : ∀ t, t ≤ tend)
    (Y : Lp ℝ 2 μ)
    (hY : Tendsto (fun n => (hX2 n tend).toLp (X n tend)) atTop (𝓝 Y)) :
    ∃ I : ι → Ω → ℝ, Martingale I ℱ μ ∧
      (∀ t, MemLp (I t) 2 μ) ∧
      (∀ t, Tendsto (fun n => ∫ ω, (X n t ω-I t ω)^2 ∂μ) atTop (𝓝 0)) ∧
      I tend =ᵐ[μ] (Y : Ω → ℝ) := by
  let V := fun t => realL2ConditionalProjection (ℱ t) μ (ℱ.le t) Y
  have hlim (t : ι) : Tendsto (fun n => (hX2 n t).toLp (X n t)) atTop (𝓝 (V t)) := by
    have h := ((realL2ConditionalProjection (ℱ t) μ (ℱ.le t)).continuous.tendsto Y).comp hY
    have he (n : ℕ) := martingale_L2_projection_identity μ ℱ (X n) (hX n) (hX2 n) t tend (htend t)
    simpa only [Function.comp_def, he] using h
  obtain ⟨I,hI,hae,hI2,herr⟩ := martingale_representative_of_L2_limit μ ℱ X hX hX2 V hlim
  have he : V tend = Y := tendsto_nhds_unique (hlim tend) hY
  refine ⟨I,hI,hI2,herr,?_⟩
  simpa only [he] using hae tend

end
end LSV
