import LSV.PlanarNaturalPathFiltration
import LSV.LocalizedContinuousLevelStops
import LSV.ScalarPathGeneratorAction

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Survival means that the entire past is strictly inside the ball. In
particular this definition distinguishes survival at the terminal time from
a first exit which happens exactly at that time. -/
def PlanarPathAlive {T : ℝ} (R : ℝ) (t : Icc (0:ℝ) T)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : Prop :=
  ‖planarStoppedPath t f‖ < R

theorem planarStoppedPath_joint_continuous {T : ℝ} :
    Continuous (fun w : Icc (0:ℝ) T × C(Icc (0:ℝ) T,ℝ×ℝ) =>
      planarStoppedPath w.1 w.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : (Icc (0:ℝ) T × C(Icc (0:ℝ) T,ℝ×ℝ)) ×
    Icc (0:ℝ) T => w.1.2 (min w.2 w.1.1))
  fun_prop

theorem planarPathAlive_isOpen {T : ℝ} (R : ℝ) (t : Icc (0:ℝ) T) :
    IsOpen {f : C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R t f} :=
  isOpen_lt (planarStoppedPath_continuous t).norm continuous_const

theorem planarPathAlive_measurableSet {T : ℝ} (R : ℝ) (t : Icc (0:ℝ) T) :
    MeasurableSet {f : C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R t f} :=
  (planarPathAlive_isOpen R t).measurableSet

theorem planarPathAlive_joint_isOpen {T : ℝ} (R : ℝ) :
    IsOpen {w : Icc (0:ℝ) T × C(Icc (0:ℝ) T,ℝ×ℝ) |
      PlanarPathAlive R w.1 w.2} :=
  isOpen_lt planarStoppedPath_joint_continuous.norm continuous_const

theorem planarPathAlive_clamp_measurableSet (T : ℝ) (hT : 0≤T) (R : ℝ) :
    MeasurableSet {w : ℝ × C(Icc (0:ℝ) T,ℝ×ℝ) |
      PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2} := by
  exact ((planarPathAlive_joint_isOpen R).preimage
    (((scalarTimeClamp T hT).continuous.comp continuous_fst).prodMk
      continuous_snd)).measurableSet

theorem planarPathAlive_iff {T : ℝ} (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    PlanarPathAlive R t f ↔ ∀u : Icc (0:ℝ) T,u≤t→‖f u‖<R := by
  letI : Nonempty (Icc (0:ℝ) T) := ⟨⟨0,le_rfl,hT⟩⟩
  rw [PlanarPathAlive,ContinuousMap.norm_lt_iff_of_nonempty]
  constructor
  · intro h u hu
    simpa only [planarStoppedPath_apply,min_eq_left hu] using h u
  · intro h u
    exact h (min u t) (min_le_right _ _)

theorem planarStoppedPath_norm_monotone {T : ℝ}
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Monotone (fun t=>‖planarStoppedPath t f‖) := by
  intro s t hst
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u
  have hh := (planarStoppedPath t f).norm_coe_le_norm (min u s)
  simpa only [planarStoppedPath_apply,
    min_eq_left ((min_le_right u s).trans hst)] using hh

theorem planarStoppedPath_norm_continuous {T : ℝ}
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t=>‖planarStoppedPath t f‖) :=
  (planarStoppedPath_joint_continuous.comp (continuous_id.prodMk continuous_const)).norm

theorem planarRunningNorm_eq {T : ℝ} (t : Icc (0:ℝ) T)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    continuousRunningNorm (fun u (g:C(Icc (0:ℝ) T,ℝ×ℝ))=>‖g u‖)
      (fun g=>g.continuous.norm) t f = ‖planarStoppedPath t f‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro u
    simpa only [continuousRunningPath,ContinuousMap.coe_mk,norm_norm,planarStoppedPath_apply]
      using (planarStoppedPath t f).norm_coe_le_norm u
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro u
    simpa only [continuousRunningPath,ContinuousMap.coe_mk,norm_norm,planarStoppedPath_apply]
      using (continuousRunningPath (fun u (g:C(Icc (0:ℝ) T,ℝ×ℝ))=>‖g u‖)
        (fun g=>g.continuous.norm) t f).norm_coe_le_norm u

/-- The first exit from the open ball, capped at the deterministic horizon.
The level process is the norm of the genuine stopped continuous path. -/
def planarPathExit (T : ℝ) (hT : 0≤T) (R : ℝ)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : Icc (0:ℝ) T := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  exact energyLevelStop (fun t g=>‖planarStoppedPath t g‖) R f

theorem planarPathExit_eq_continuousLevelStop (T : ℝ) (hT : 0≤T) (R : ℝ)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
    planarPathExit T hT R f =
      continuousLevelStop (fun u (g:C(Icc (0:ℝ) T,ℝ×ℝ))=>‖g u‖)
        (fun g=>g.continuous.norm) R f := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  simp only [planarPathExit,continuousLevelStop,energyLevelStop,planarRunningNorm_eq]

theorem planarPathExit_isStoppingTime (T : ℝ) (hT : 0≤T) (R : ℝ) :
    IsStoppingTime (planarNaturalPathFiltration T)
      (fun f=>(planarPathExit T hT R f : WithTop (Icc (0:ℝ) T))) := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  apply energyLevelStop_isStoppingTime (planarNaturalPathFiltration T)
    (fun t f=>‖planarStoppedPath t f‖) _
    planarStoppedPath_norm_continuous planarStoppedPath_norm_monotone R
  intro t
  exact planarPathPast_stronglyMeasurable t _ (planarStoppedPath_continuous t).norm
    (planarStoppedPath_past t (fun f=>‖f‖))

theorem planarPathExit_measurable (T : ℝ) (hT : 0≤T) (R : ℝ) :
    Measurable (planarPathExit T hT R) := by
  apply measurable_of_Iic
  intro t
  have hh := (planarNaturalPathFiltration T).le t _
    (planarPathExit_isStoppingTime T hT R t)
  simpa only [preimage,mem_Iic,WithTop.coe_le_coe] using hh

theorem planarPathAlive_le_exit (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ha : PlanarPathAlive R t f) : t≤planarPathExit T hT R f := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  apply le_sInf
  intro u hu
  by_contra! hlt
  exact (not_le.mpr ha) (hu.trans (planarStoppedPath_norm_monotone f hlt.le))

theorem planarPathExit_le_of_not_alive (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ha : ¬PlanarPathAlive R t f) : planarPathExit T hT R f≤t := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  exact sInf_le (le_of_not_gt ha)

/-- If the path has ceased to survive by time t, its capped exit is a
genuine exit. This includes an initial point outside the ball and a first
crossing exactly at the terminal time. -/
theorem planarPathExit_boundary_of_not_alive (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ha : ¬PlanarPathAlive R t f) : R≤‖f (planarPathExit T hT R f)‖ := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  have hnon : ({u : Icc (0:ℝ) T | R≤‖planarStoppedPath u f‖}).Nonempty :=
    ⟨t,le_of_not_gt ha⟩
  have hclosed : IsClosed {u : Icc (0:ℝ) T | R≤‖planarStoppedPath u f‖} :=
    isClosed_le continuous_const (planarStoppedPath_norm_continuous f)
  have hh : R≤‖planarStoppedPath (planarPathExit T hT R f) f‖ :=
    IsClosed.sInf_mem hnon hclosed
  by_contra! hsmall
  apply (not_lt.mpr hh)
  apply (planarPathAlive_iff hT R _ f).mpr
  intro u hu
  rcases hu.eq_or_lt with he | he
  · simpa only [he] using hsmall
  · by_contra! hn
    have hb : ‖f u‖≤‖planarStoppedPath u f‖ := by
      simpa only [planarStoppedPath_apply,min_self]
        using (planarStoppedPath u f).norm_coe_le_norm u
    have hs : planarPathExit T hT R f≤u := sInf_le (hn.trans hb)
    exact (not_le.mpr he) hs

/-- A path which has left the ball by time `t` either starts far from the
origin or has made a large displacement by its exit time.  This elementary
decomposition is useful when applying fourth-moment estimates to stopped
 martingales: those estimates control increments, not the initial position. -/
theorem planarPathExit_bad_event_subset (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ha : ¬PlanarPathAlive R t f) :
    R/2 ≤ ‖f ⟨0,⟨le_rfl,hT⟩⟩‖ ∨
      R/2 ≤ ‖f (planarPathExit T hT R f)-f ⟨0,⟨le_rfl,hT⟩⟩‖ := by
  have hb := planarPathExit_boundary_of_not_alive T hT R t f ha
  by_cases h0 : R/2 ≤ ‖f ⟨0,⟨le_rfl,hT⟩⟩‖
  · exact Or.inl h0
  · right
    have h0' : ‖f ⟨0,⟨le_rfl,hT⟩⟩‖ < R/2 := lt_of_not_ge h0
    have htri : ‖f (planarPathExit T hT R f)‖ ≤
        ‖f (planarPathExit T hT R f)-f ⟨0,⟨le_rfl,hT⟩⟩‖ +
          ‖f ⟨0,⟨le_rfl,hT⟩⟩‖ := by
      simpa only [sub_add_cancel] using
        (norm_add_le (f (planarPathExit T hT R f)-f ⟨0,⟨le_rfl,hT⟩⟩)
          (f ⟨0,⟨le_rfl,hT⟩⟩))
    linarith

theorem planarPathAlive_iff_lt_exit (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (ht : t.1<T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    PlanarPathAlive R t f ↔ t<planarPathExit T hT R f := by
  letI : Fact ((0:ℝ)≤T) := ⟨hT⟩
  have hn : t≠(⊤:Icc (0:ℝ) T) := by
    intro he
    have hv := congrArg Subtype.val he
    exact (ne_of_lt ht) hv
  have he := energyLevelStop_le_iff (fun u g=>‖planarStoppedPath u g‖)
    planarStoppedPath_norm_continuous planarStoppedPath_norm_monotone R f t
  change planarPathExit T hT R f≤t ↔ _ at he
  simpa only [PlanarPathAlive,hn,false_or,not_le] using not_congr he.symm

theorem planarPathAlive_iff_lt_exit_ae (T : ℝ) (hT : 0≤T) (R : ℝ)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    ∀ᵐs ∂volume.restrict (Ioc (0:ℝ) T),
      PlanarPathAlive R (scalarTimeClamp T hT s) f ↔
        s<(planarPathExit T hT R f).1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (volume.ae_ne T)] with s hs hne
  have hv : (scalarTimeClamp T hT s).1=s := by
    simp only [scalarTimeClamp,ContinuousMap.coe_mk,min_eq_right hs.2,
      max_eq_right hs.1.le]
  have ht : (scalarTimeClamp T hT s).1<T := by
    rw [hv]
    exact lt_of_le_of_ne hs.2 hne
  have hh := planarPathAlive_iff_lt_exit T hT R (scalarTimeClamp T hT s) ht f
  change PlanarPathAlive R (scalarTimeClamp T hT s) f ↔
    (scalarTimeClamp T hT s).1<(planarPathExit T hT R f).1 at hh
  simpa only [hv] using hh

/-- A test vanishing outside the open ball sees the stopped path exactly
as the killed path, also at the cap T and for initial points outside. -/
theorem planarPathExit_test_identity (T : ℝ) (hT : 0≤T) (R : ℝ)
    (φ : ℝ×ℝ→ℝ) (hφ : ∀z,R≤‖z‖→φ z=0)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    φ (f (min t (planarPathExit T hT R f))) =
      {g | PlanarPathAlive R t g}.indicator (fun g=>φ (g t)) f := by
  classical
  by_cases ha : PlanarPathAlive R t f
  · rw [min_eq_left (planarPathAlive_le_exit T hT R t f ha),
      indicator_of_mem (show f∈{g | PlanarPathAlive R t g} from ha)]
  · rw [min_eq_right (planarPathExit_le_of_not_alive T hT R t f ha),
      indicator_of_notMem (show f∉{g | PlanarPathAlive R t g} from ha)]
    exact hφ _ (planarPathExit_boundary_of_not_alive T hT R t f ha)

theorem planarPathAlive_of_le {T : ℝ} (R : ℝ) (s t : Icc (0:ℝ) T)
    (hst : s≤t) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ht : PlanarPathAlive R t f) : PlanarPathAlive R s f :=
  (planarStoppedPath_norm_monotone f hst).trans_lt ht

theorem planarPathAlive_mono_radius {T : ℝ} (R S : ℝ) (hRS : R≤S)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ))
    (ha : PlanarPathAlive R t f) : PlanarPathAlive S t f :=
  ha.trans_le hRS

theorem planarPathAlive_iff_lt_exit_or_terminal (T : ℝ) (hT : 0≤T) (R : ℝ)
    (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    PlanarPathAlive R t f ↔ t<planarPathExit T hT R f ∨
      PlanarPathAlive R ⟨T,hT,le_rfl⟩ f := by
  by_cases ht : t.1<T
  · constructor
    · exact fun ha=>Or.inl ((planarPathAlive_iff_lt_exit T hT R t ht f).mp ha)
    · rintro (ha | ha)
      · exact (planarPathAlive_iff_lt_exit T hT R t ht f).mpr ha
      · exact planarPathAlive_of_le R t _ t.2.2 f ha
  · have he : t=⟨T,hT,le_rfl⟩ := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht))
    have hn : ¬t<planarPathExit T hT R f := by
      intro hl
      have hx := (planarPathExit T hT R f).2.2
      have hl' : t.1<(planarPathExit T hT R f).1 := hl
      rw [he] at hl'
      exact (not_lt.mpr hx) hl'
    constructor
    · intro ha
      exact Or.inr (he ▸ ha)
    · rintro (hl | ha)
      · exact (hn hl).elim
      · simpa only [he] using ha

theorem planarStoppedPath_norm_le {T : ℝ} (t : Icc (0:ℝ) T)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ‖planarStoppedPath t f‖≤‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro u
  exact f.norm_coe_le_norm (min u t)

/-- Survival in an exhausting sequence of balls is eventually certain
path by path, simultaneously for every time. No supremum moment is needed. -/
theorem planarPathAlive_exhausts {T : ℝ} (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    ∃N:ℕ,∀n≥N,∀t:Icc (0:ℝ) T,PlanarPathAlive (n+1:ℝ) t f := by
  obtain ⟨N,hN⟩:=exists_nat_gt ‖f‖
  refine ⟨N,fun n hn t=>?_⟩
  have hcast : (N:ℝ)≤(n:ℝ) := by exact_mod_cast hn
  have hh := planarStoppedPath_norm_le t f
  change ‖planarStoppedPath t f‖<(n:ℝ)+1
  linarith

end
end LSV
