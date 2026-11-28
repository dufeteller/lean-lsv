import LSV.PlanarPathExit
import Mathlib.MeasureTheory.Measure.Prokhorov

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Tightness transfers from tight approximations which agree with the original
random paths outside uniformly small bad events. The approximation may depend
on the requested error, as it does for exit radii tending to infinity. -/
theorem tight_of_tight_approximations
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] (P : ℕ → ProbabilityMeasure X)
    (happrox : ∀ δ : ℝ, 0 < δ →
      ∃ F : ℕ → X → X,
        (∀ i, Measurable (F i)) ∧
        IsTightMeasureSet (range (fun i => (P i : Measure X).map (F i))) ∧
        ∀ i, (P i : Measure X) {x | F i x ≠ x} ≤ ENNReal.ofReal δ) :
    IsTightMeasureSet (range (fun i => (P i : Measure X))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, by simp [htop]⟩
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨F, hF, htight, hbad⟩ := happrox (ε.toReal / 2) (by positivity)
  obtain ⟨K, hK, hmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight
      (ENNReal.ofReal (ε.toReal / 2)) (by positivity)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  have hs : Kᶜ ⊆ {x | F i x ≠ x} ∪ (F i ⁻¹' Kᶜ) := by
    intro x hx
    by_cases he : F i x = x
    · exact Or.inr (by simpa [he] using hx)
    · exact Or.inl he
  calc
    (P i : Measure X) Kᶜ ≤ (P i : Measure X) {x | F i x ≠ x} +
        (P i : Measure X) (F i ⁻¹' Kᶜ) :=
      (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε.toReal / 2) +
        ((P i : Measure X).map (F i)) Kᶜ := by
      rw [Measure.map_apply (hF i) hK.measurableSet.compl]
      exact add_le_add (hbad i) le_rfl
    _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) :=
      add_le_add le_rfl (hmass _ ⟨i, rfl⟩)
    _ = ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal htop]

/-- The genuine exit-stopped path, rather than a stop at the terminal time. -/
def planarExitStoppedPath (T : ℝ) (hT : 0 ≤ T) (R : ℝ)
    (f : C(Icc (0 : ℝ) T, ℝ × ℝ)) : C(Icc (0 : ℝ) T, ℝ × ℝ) :=
  planarStoppedPath (planarPathExit T hT R f) f

theorem planarExitStoppedPath_measurable (T : ℝ) (hT : 0 ≤ T) (R : ℝ) :
    Measurable (planarExitStoppedPath T hT R) :=
  planarStoppedPath_joint_continuous.measurable.comp
    ((planarPathExit_measurable T hT R).prodMk measurable_id)

theorem planarExitStoppedPath_eq_self_of_alive (T : ℝ) (hT : 0 ≤ T)
    (R : ℝ) (f : C(Icc (0 : ℝ) T, ℝ × ℝ))
    (ha : PlanarPathAlive R ⟨T, hT, le_rfl⟩ f) :
    planarExitStoppedPath T hT R f = f := by
  have he : planarPathExit T hT R f = ⟨T, hT, le_rfl⟩ :=
    le_antisymm (planarPathExit T hT R f).2.2
      (planarPathAlive_le_exit T hT R _ f ha)
  apply ContinuousMap.ext
  intro u
  simp only [planarExitStoppedPath, he, planarStoppedPath_apply,
    min_eq_left (show u ≤ (⟨T, hT, le_rfl⟩ : Icc (0 : ℝ) T) from u.2.2)]

/-- Exit-localized tightness with the radius chosen after the error tolerance. -/
theorem tight_of_exit_stopped_tight
    (T : ℝ) (hT : 0 ≤ T)
    (P : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ))
    (hloc : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ,
      IsTightMeasureSet (range (fun i =>
        (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)).map
          (planarExitStoppedPath T hT R))) ∧
      ∀ i, (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
        {f | ¬PlanarPathAlive R ⟨T, hT, le_rfl⟩ f} ≤ ENNReal.ofReal δ) :
    IsTightMeasureSet (range (fun i =>
      (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)))) := by
  apply tight_of_tight_approximations P
  intro δ hδ
  obtain ⟨R, ht, hb⟩ := hloc δ hδ
  refine ⟨fun _ => planarExitStoppedPath T hT R,
    fun _ => planarExitStoppedPath_measurable T hT R, ht, ?_⟩
  intro i
  apply (measure_mono (show {f | planarExitStoppedPath T hT R f ≠ f} ⊆
    {f | ¬PlanarPathAlive R ⟨T, hT, le_rfl⟩ f} from ?_)).trans (hb i)
  intro f hf ha
  exact hf (planarExitStoppedPath_eq_self_of_alive T hT R f ha)

theorem planarStoppedPath_eq_self_of_alive {T : ℝ} (hT : 0 ≤ T) (R : ℝ)
    (f : C(Icc (0 : ℝ) T, ℝ × ℝ))
    (ha : PlanarPathAlive R ⟨T, hT, le_rfl⟩ f) :
    planarStoppedPath ⟨T, hT, le_rfl⟩ f = f := by
  apply ContinuousMap.ext
  intro u
  have hu : u ≤ ⟨T, hT, le_rfl⟩ := u.2.2
  have hnorm := (planarPathAlive_iff hT R ⟨T, hT, le_rfl⟩ f).mp ha u hu
  rw [planarStoppedPath_apply, min_eq_left hu]

theorem tight_of_stopped_tight_and_bad_event
    {T R : ℝ} (hT : 0 ≤ T)
    (P : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ))
    (Q : ℕ → ProbabilityMeasure C(Icc (0 : ℝ) T, ℝ × ℝ))
    (hQ : ∀ i, Q i = (P i).map (planarStoppedPath ⟨T, hT, le_rfl⟩))
    (hbad : ∀ ε : ℝ, 0 < ε → ∀ i,
      (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
        {f | ¬PlanarPathAlive R ⟨T, hT, le_rfl⟩ f} ≤ ENNReal.ofReal ε)
    (hQtight : IsTightMeasureSet (range (fun i => (Q i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))))) :
    IsTightMeasureSet (range (fun i => (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)))) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · obtain ⟨K, hK, _⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hQtight 1 (by norm_num)
    exact ⟨K, hK, by simp [htop]⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  have hbad' := hbad (ε.toReal / 2) (by positivity)
  obtain ⟨K, hK, hKmass⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hQtight
      (ENNReal.ofReal (ε.toReal / 2)) (by positivity)
  refine ⟨K, hK, ?_⟩
  rintro _ ⟨i, rfl⟩
  · have hbad_i := hbad' i
    have hsubset : {f | f ∉ K} ⊆
        {f | ¬PlanarPathAlive R ⟨T, hT, le_rfl⟩ f} ∪
          (planarStoppedPath ⟨T, hT, le_rfl⟩ ⁻¹' (Kᶜ)) := by
      intro f hf
      by_cases ha : PlanarPathAlive R ⟨T, hT, le_rfl⟩ f
      · right
        have heq := planarStoppedPath_eq_self_of_alive hT R f ha
        simpa [heq] using hf
      · exact Or.inl ha
    have hm := measure_mono (μ := (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))) hsubset
    calc
      (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)) {f | f ∉ K}
          ≤ (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
              {f | ¬PlanarPathAlive R ⟨T, hT, le_rfl⟩ f} +
            (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
              (planarStoppedPath ⟨T, hT, le_rfl⟩ ⁻¹' (Kᶜ)) :=
        hm.trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (ε.toReal / 2) +
          (Q i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)) (Kᶜ) := by
        refine add_le_add hbad_i ?_
        have heq :
            (Q i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ)) (Kᶜ) =
              (P i : Measure C(Icc (0 : ℝ) T, ℝ × ℝ))
                (planarStoppedPath ⟨T, hT, le_rfl⟩ ⁻¹' Kᶜ) := by
          rw [hQ i]
          exact Measure.map_apply (planarStoppedPath_continuous _).measurable
            hK.measurableSet.compl
        exact heq.symm.le
      _ ≤ ENNReal.ofReal (ε.toReal / 2) + ENNReal.ofReal (ε.toReal / 2) :=
        add_le_add le_rfl (hKmass _ ⟨i, rfl⟩)
      _ = ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
          ENNReal.ofReal_toReal htop]

end
end LSV
