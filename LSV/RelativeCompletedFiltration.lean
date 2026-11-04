import LSV.FiniteHorizonBrownian

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Completion relative to the fixed ambient sigma-algebra: its sets are
ambient-measurable sets equal almost everywhere to a set in m. This adds all
ambient-measurable null sets without replacing the underlying measure space. -/
def relativeAeSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) : MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∃ u : Set Ω,MeasurableSet[m] u ∧ s=ᵐ[μ]u
  measurableSet_empty := ⟨@MeasurableSet.empty Ω mΩ,∅,
    @MeasurableSet.empty Ω m,Filter.EventuallyEq.rfl⟩
  measurableSet_compl := by
    rintro s ⟨hs,u,hu,he⟩
    refine ⟨hs.compl,uᶜ,hu.compl,?_⟩
    filter_upwards [he] with ω hω
    simp only [mem_compl_iff,hω]
  measurableSet_iUnion := by
    intro f hf
    choose hm u hu he using hf
    refine ⟨MeasurableSet.iUnion hm,⋃ n,u n,MeasurableSet.iUnion hu,?_⟩
    filter_upwards [ae_all_iff.mpr he] with ω hω
    simp only [mem_iUnion]
    simp_rw [hω]

theorem relativeAeSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) : @relativeAeSigma Ω mΩ μ m ≤ mΩ :=
  fun _ hs => hs.1

theorem le_relativeAeSigma {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (hm : m ≤ mΩ) : m ≤ @relativeAeSigma Ω mΩ μ m :=
  fun s hs => ⟨hm s hs,s,hs,Filter.EventuallyEq.rfl⟩

theorem relativeAeSigma_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m n : MeasurableSpace Ω} (hmn : m ≤ n) :
    @relativeAeSigma Ω mΩ μ m ≤ @relativeAeSigma Ω mΩ μ n := by
  rintro s ⟨hs,u,hu,he⟩
  exact ⟨hs,u,hmn u hu,he⟩

/-- A measurable real variable with an m-measurable almost-sure version
is exactly measurable for the relative completion of m. -/
theorem measurable_relativeAeSigma_of_aestronglyMeasurable {Ω : Type*}
    [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (m : MeasurableSpace Ω)
    (f : Ω → ℝ) (hf : @Measurable Ω ℝ mΩ inferInstance f) (ha : AEStronglyMeasurable[m] f μ) :
    Measurable[@relativeAeSigma Ω mΩ μ m] f := by
  obtain ⟨g,hg,he⟩ := ha
  intro s hs
  refine ⟨hf hs,g ⁻¹' s,hg.measurable hs,?_⟩
  filter_upwards [he] with ω hω
  simp only [mem_preimage,hω]

/-- Relative completion at each time, using null sets of the ambient law
rather than null sets of the trimmed law at that time. -/
def relativeCompletedFiltration {Ω ι : Type*} [mΩ : MeasurableSpace Ω] [Preorder ι]
    (μ : Measure Ω) (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) :
    Filtration ι (inferInstance : MeasurableSpace Ω) where
  seq t := relativeAeSigma μ (ℱ t)
  mono' _ _ h := relativeAeSigma_mono μ (ℱ.mono h)
  le' t := relativeAeSigma_le μ (ℱ t)

theorem le_relativeCompletedFiltration {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω)
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω)) (t : ι) :
    ℱ t≤relativeCompletedFiltration μ ℱ t := le_relativeAeSigma μ (ℱ t) (ℱ.le t)

/-- Independence survives relative completion of the past sigma-algebra. -/
theorem indep_relativeAeSigma_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) (m n : MeasurableSpace Ω) (hi : Indep m n μ) :
    Indep (@relativeAeSigma Ω mΩ μ m) n μ := by
  apply (Indep_iff _ _ μ).mpr
  rintro s t ⟨hs,u,hu,he⟩ ht
  have hμs : μ s=μ u := measure_congr he
  have hμst : μ (s∩t)=μ (u∩t) := by
    apply measure_congr
    filter_upwards [he] with ω hω
    simp only [mem_inter_iff,hω]
  rw [hμst,hμs]
  exact (Indep_iff _ _ μ).mp hi u t hu ht

/-- Brownian motion remains Brownian in this explicitly constructed
augmentation. No right-continuity or completeness assumption is added. -/
theorem FiniteHorizonBrownian.relativeCompleted {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {T : ℝ} {hT : 0≤T} {μ : Measure Ω}
    {ℱ : Filtration (Icc (0:ℝ) T) (inferInstance : MeasurableSpace Ω)}
    {W : Icc (0:ℝ) T → Ω → ℝ} (hW : FiniteHorizonBrownian T hT μ ℱ W) :
    FiniteHorizonBrownian T hT μ (relativeCompletedFiltration μ ℱ) W := by
  refine ⟨fun t => (hW.stronglyAdapted t).mono (le_relativeCompletedFiltration μ ℱ t),
    hW.continuous_ae,hW.zero_ae,hW.increment_law,?_⟩
  intro s t hst
  exact indep_relativeAeSigma_left μ _ _ (hW.increment_indep s t hst)

/-- Measurable coordinate variables having adapted almost-sure versions
are exactly strongly adapted to the relative completed filtration. -/
theorem stronglyAdapted_relativeCompleted_of_ae {Ω ι : Type*}
    [mΩ : MeasurableSpace Ω] [Preorder ι] (μ : Measure Ω)
    (ℱ : Filtration ι (inferInstance : MeasurableSpace Ω))
    (X : ι → Ω → ℝ) (hX : ∀ t,Measurable (X t))
    (ha : ∀ t,AEStronglyMeasurable[ℱ t] (X t) μ) :
    StronglyAdapted (relativeCompletedFiltration μ ℱ) X :=
  fun t => (measurable_relativeAeSigma_of_aestronglyMeasurable μ (ℱ t) (X t)
    (hX t) (ha t)).stronglyMeasurable

end
end LSV
