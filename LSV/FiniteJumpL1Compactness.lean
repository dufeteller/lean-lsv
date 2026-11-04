import LSV.CompactFiniteApproximation

open MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
namespace LSV
noncomputable section

def compactTimeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

instance compactTimeMeasure_finite (T : ℝ) : IsFiniteMeasure (compactTimeMeasure T) := by
  unfold compactTimeMeasure
  infer_instance

theorem rightHeaviside_interval_integrable (T a : ℝ) :
    Integrable (rightHeaviside a) (compactTimeMeasure T) := by
  apply Measure.integrableOn_of_bounded (M := 1) (by simp) (rightHeaviside_measurable a).aestronglyMeasurable
  exact ae_of_all _ (fun t => by by_cases ht : a < t <;> simp [rightHeaviside,ht])

theorem finiteJumpPath_interval_integrable {N : ℕ} (T initial : ℝ) (times jumps : Fin N → ℝ) :
    Integrable (finiteJumpPath initial times jumps) (compactTimeMeasure T) := by
  have hc : Integrable (fun _ : ℝ => initial) (compactTimeMeasure T) := integrable_const _
  exact hc.add (integrable_finsetSum Finset.univ (fun i _ =>
    (rightHeaviside_interval_integrable T (times i)).const_mul (jumps i)))

/-- Concrete representatives of a finite L1 linear combination. -/
theorem finite_L1_span_representative {ι : Type*} [Fintype ι] (μ : Measure ℝ)
    (b : ι → ℝ → ℝ) (hb : ∀ i, Integrable (b i) μ) (c : ι → ℝ) :
    (∑ i, c i • (hb i).toL1 (b i)) =ᵐ[μ] (fun t => ∑ i, c i*b i t) := by
  have hs := Lp.coeFn_finsetSum Finset.univ (fun i => c i • (hb i).toL1 (b i))
  have hi (i : ι) : (c i • (hb i).toL1 (b i) : Lp ℝ 1 μ) =ᵐ[μ] (fun t => c i*b i t) := by
    have hsm := Lp.coeFn_smul (c i) ((hb i).toL1 (b i))
    filter_upwards [hsm,(hb i).coeFn_toL1] with t ht hp
    simpa only [Pi.smul_apply,smul_eq_mul,hp] using ht
  filter_upwards [hs,Filter.eventually_all.mpr hi] with t ht hi
  change (∑ i, c i • (hb i).toL1 (b i)) t= _ at ht ⊢
  rw [ht]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact hi i

/-- Strong compactness of finite jump paths with a common time interval,
bounded initial value and bounded total variation. No limit is assumed. -/
theorem finiteJumpPath_L1_totallyBounded (T V : ℝ) (hV : 0 ≤ V) :
    TotallyBounded {u : Lp ℝ 1 (compactTimeMeasure T) | ∃ N : ℕ,
      ∃ initial : ℝ, ∃ times jumps : Fin N → ℝ,
      (∀ i, times i ∈ Icc 0 T) ∧ |initial| ≤ V ∧ (∑ i, |jumps i|) ≤ V ∧
      u=(finiteJumpPath_interval_integrable T initial times jumps).toL1
        (finiteJumpPath initial times jumps)} := by
  classical
  apply totallyBounded_of_compact_approximations
  intro ε hε
  let δ := ε/(V+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨M,centers,hcover⟩ := compact_time_centers T δ hδ
  let b : Option (Fin M) → ℝ → ℝ := fun k => match k with
    | none => fun _ => 1
    | some k => rightHeaviside (centers k)
  have hb (k : Option (Fin M)) : Integrable (b k) (compactTimeMeasure T) := by
    cases k with
    | none => exact integrable_const _
    | some k => exact rightHeaviside_interval_integrable T _
  let Q := fun c : Option (Fin M) → ℝ => ∑ k, c k • (hb k).toL1 (b k)
  let K := Q '' Icc (fun _ => -V) (fun _ => V)
  refine ⟨K,compact_finite_span (fun k => (hb k).toL1 (b k)) V,?_⟩
  rintro u ⟨N,initial,times,jumps,ht,hinit,hvar,rfl⟩
  choose assign ha using (fun i => hcover (times i) (ht i))
  let c : Option (Fin M) → ℝ := fun k => match k with
    | none => initial
    | some k => ∑ i, if assign i=k then jumps i else 0
  have hc (k : Option (Fin M)) : |c k| ≤ V := by
    cases k with
    | none => exact hinit
    | some k => exact (coarse_jump_coefficient_bound jumps assign k).trans hvar
  have hci : c ∈ Icc (fun _ => -V) (fun _ => V) := by
    constructor <;> intro k
    · exact (abs_le.mp (hc k)).1
    · exact (abs_le.mp (hc k)).2
  refine ⟨Q c,⟨c,hci,rfl⟩,?_⟩
  let coarse := finiteJumpPath initial (fun i => centers (assign i)) jumps
  have hi := finiteJumpPath_interval_integrable T initial (fun i => centers (assign i)) jumps
  have he : Q c=hi.toL1 coarse := by
    apply Lp.ext
    have hs := finite_L1_span_representative (compactTimeMeasure T) b hb c
    filter_upwards [hs,hi.coeFn_toL1] with t hs ht
    rw [ht,hs]
    simpa only [Fintype.sum_option,c,b,mul_one] using
      (finiteJumpPath_coarse_span initial jumps centers assign t).symm
  rw [he,actual_toL1_distance]
  have hh := finiteJumpPath_coarse_error initial times jumps centers assign δ ha
  have hrestr : (∫ t, |finiteJumpPath initial times jumps t-coarse t| ∂compactTimeMeasure T) ≤
      (∫ t, |finiteJumpPath initial times jumps t-coarse t|) :=
    setIntegral_le_integral hh.1.abs (ae_of_all _ (fun _ => abs_nonneg _))
  have hv := mul_le_mul_of_nonneg_left hvar hδ.le
  have hd : δ*V ≤ ε := by
    have heq : δ*(V+1)=ε := div_mul_cancel₀ ε (by linarith)
    nlinarith
  exact hrestr.trans (hh.2.trans (hv.trans hd))
end
end LSV
