import LSV.PlanarTightnessFromStopped

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section

/-- A tight family of approximating paths, equal to the original paths
outside events whose probabilities tend to zero, gives tightness of the
entire original sequence. The finite prefix is retained, not discarded. -/
theorem tight_of_tight_maps_and_vanishing_error {E : Type*}
    [MetricSpace E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ℕ→ProbabilityMeasure E) (F : ℕ→E→E) (hF : ∀m,Measurable (F m))
    (ht : IsTightMeasureSet (range (fun m=>(P m:Measure E).map (F m))))
    (ε : ℕ→ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hb : ∀m,(P m:Measure E) {u | F m u≠u}≤ENNReal.ofReal (ε m)) :
    IsTightMeasureSet (range (fun m=>(P m:Measure E))) := by
  classical
  have hfinite (N:ℕ) : IsTightMeasureSet (range (fun m:Fin N=>(P m:Measure E))) := by
    let S : Set (ProbabilityMeasure E) := range (fun m:Fin N=>P m)
    have hc : IsCompact S := (finite_range _).isCompact
    have hh := isTightMeasureSet_of_isCompact_closure
      (show IsCompact (closure S) by simpa only [hc.isClosed.closure_eq] using hc)
    convert hh using 1
    ext ν
    constructor
    · rintro ⟨m,rfl⟩
      exact ⟨P m,⟨m,rfl⟩,rfl⟩
    · rintro ⟨p,⟨m,rfl⟩,rfl⟩
      exact ⟨m,rfl⟩
  apply tight_of_tight_approximations P
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.mp (he.eventually (Iio_mem_nhds hδ))
  let G := fun m=>if N≤m then F m else id
  have hG (m) : Measurable (G m) := by dsimp [G]; split_ifs; exact hF m; exact measurable_id
  refine ⟨G,hG,?_,?_⟩
  · apply (ht.union (hfinite N)).subset
    rintro ν ⟨m,rfl⟩
    by_cases hm : N≤m
    · exact Or.inl ⟨m,by simp [G,hm]⟩
    · apply Or.inr
      refine ⟨⟨m,lt_of_not_ge hm⟩,?_⟩
      simp [G,hm,Measure.map_id]
  · intro m
    by_cases hm : N≤m
    · simpa only [G,if_pos hm] using (hb m).trans (ENNReal.ofReal_le_ofReal (hN m hm).le)
    · simp [G,hm]

/-- Removing the true first-exit stops from a diagonal family. -/
theorem tight_of_exit_stopped_tight_and_vanishing_exit
    (T : ℝ) (hT : 0≤T) (P : ℕ→ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (R ε : ℕ→ℝ) (he : Tendsto ε atTop (𝓝 0))
    (ht : IsTightMeasureSet (range (fun m=>(P m:Measure _).map (planarExitStoppedPath T hT (R m)))))
    (hb : ∀m,(P m:Measure _).real {u | ¬PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u}≤ε m) :
    IsTightMeasureSet (range (fun m=>(P m:Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) := by
  apply tight_of_tight_maps_and_vanishing_error P
    (fun m=>planarExitStoppedPath T hT (R m))
    (fun m=>planarExitStoppedPath_measurable T hT (R m)) ht ε he
  intro m
  have hh : (P m:Measure _) {u | ¬PlanarPathAlive (R m) ⟨T,hT,le_rfl⟩ u}≤ENNReal.ofReal (ε m) := by
    have h := ENNReal.ofReal_le_ofReal (hb m)
    simpa only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] using h
  apply (measure_mono ?_).trans hh
  intro u hu ha
  exact hu (planarExitStoppedPath_eq_self_of_alive T hT (R m) u ha)

end
end LSV
