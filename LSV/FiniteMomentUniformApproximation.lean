import LSV.FourierTestDensity

open MeasureTheory Set Filter
open scoped BigOperators ContDiff
set_option autoImplicit false

namespace LSV
noncomputable section

/-- With monotone switching times, the genuine jump interpolation takes
one of the original endpoint values at every real time, including both tails. -/
theorem finiteJumpPath_endpoint {N : ℕ} (E : Fin (N+1) → ℝ)
    (times : Fin N → ℝ) (hmono : Monotone times) (t : ℝ) :
    ∃ k : Fin (N+1), finiteJumpPath (E 0) times (fun i => E i.succ-E i.castSucc) t=E k := by
  classical
  let I := Finset.univ.filter (fun i => times i < t)
  by_cases hI : I.Nonempty
  · let k := I.max' hI
    have hk : times k < t := (Finset.mem_filter.mp (I.max'_mem hI)).2
    have hiff (i : Fin N) : times i < t ↔ i ≤ k := by
      constructor
      · intro hi
        exact I.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
      · intro hi
        exact (hmono hi).trans_lt hk
    have he : (∑ i : Fin N, (E i.succ-E i.castSucc)*rightHeaviside (times i) t)=
        ∑ i ∈ Finset.Iic k, (E i.succ-E i.castSucc) := by
      conv_rhs => rw [← Finset.sum_ite_mem_eq]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ≤ k
      · simp [rightHeaviside,(hiff i).mpr hi,hi]
      · have ht : ¬times i < t := by simpa only [hiff i] using hi
        simp [rightHeaviside,ht,hi]
    refine ⟨k.succ,?_⟩
    unfold finiteJumpPath
    rw [he,Fin.sum_Iic_sub k E]
    ring
  · have hn (i : Fin N) : ¬times i < t := by
      intro hi
      exact hI ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    refine ⟨0,?_⟩
    simp [finiteJumpPath,rightHeaviside,hn]

/-- Probability pairing is stable under uniform test approximation on the
actual fundamental rectangle. No volume factor is lost or inserted. -/
theorem densityTestPairing_uniform_bound (Lx Ly : ℝ) (p φ : ℝ × ℝ → ℝ)
    (hp : Continuous p) (hφ : Continuous φ) (hp0 : ∀ z, 0 ≤ p z)
    (hmass : rectIntegral Lx Ly (fun x y => p (x,y))=1) (δ : ℝ)
    (hbound : ∀ z ∈ fundamentalRectangle Lx Ly, |φ z| ≤ δ) :
    |densityTestPairing Lx Ly p φ| ≤ δ := by
  have ha := abs_rectIntegral_le Lx Ly (fun z => p z*φ z) (hp.mul hφ)
  have hd := rectIntegral_mono_on Lx Ly (fun z => |p z*φ z|) (fun z => δ*p z)
    (hp.mul hφ).abs (continuous_const.mul hp) (fun z hz => by
      rw [abs_mul,abs_of_nonneg (hp0 z)]
      have hh := mul_le_mul_of_nonneg_left (hbound z hz) (hp0 z)
      nlinarith)
  rw [rectIntegral_const_mul,hmass,mul_one] at hd
  exact ha.trans hd

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

theorem momentInterpolant_endpoint (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (t : ℝ) :
    ∃ k : Fin (N+1), s.momentInterpolant φ t=
      densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p φ := by
  unfold momentInterpolant
  apply finiteJumpPath_endpoint (fun k => densityTestPairing g.initial.Lx g.initial.Ly (s.D k).p φ)
    (fun i : Fin N => (i.val:ℝ)*g.tau) _ t
  intro i j hij
  have hc : (i.val:ℝ) ≤ (j.val:ℝ) := Nat.cast_le.mpr hij
  exact mul_le_mul_of_nonneg_right hc g.positive_tau.le

theorem momentInterpolant_uniform_bound (s : g.FiniteFourierTrajectory m κ)
    (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (δ : ℝ)
    (hbound : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z| ≤ δ) (t : ℝ) :
    |s.momentInterpolant φ t| ≤ δ := by
  obtain ⟨k,hk⟩ := s.momentInterpolant_endpoint φ t
  rw [hk]
  exact densityTestPairing_uniform_bound _ _ _ φ (s.D k).sp.continuous hφ
    (fun z => (s.D k).pp z |>.le) (s.mass k) δ hbound

theorem momentInterpolant_sub (s : g.FiniteFourierTrajectory m κ) (φ ψ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hψ : Continuous ψ) (t : ℝ) :
    s.momentInterpolant (fun z => φ z-ψ z) t=s.momentInterpolant φ t-s.momentInterpolant ψ t := by
  have he : (fun z => φ z-ψ z)=(fun z => φ z+(-1)*ψ z) := by funext z; ring
  rw [he,s.momentInterpolant_add φ (fun z => (-1)*ψ z) hφ (continuous_const.mul hψ) t,
    s.momentInterpolant_const_mul]
  ring

theorem momentInterpolant_uniform_approximation (s : g.FiniteFourierTrajectory m κ)
    (φ ψ : ℝ × ℝ → ℝ) (hφ : Continuous φ) (hψ : Continuous ψ) (δ : ℝ)
    (hbound : ∀ z ∈ fundamentalRectangle g.initial.Lx g.initial.Ly, |φ z-ψ z| ≤ δ) (t : ℝ) :
    |s.momentInterpolant φ t-s.momentInterpolant ψ t| ≤ δ := by
  rw [← s.momentInterpolant_sub φ ψ hφ hψ t]
  exact s.momentInterpolant_uniform_bound _ (hφ.sub hψ) δ hbound t
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
