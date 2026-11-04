import LSV.WeakTruncation

open MeasureTheory Filter Set
open scoped Topology
namespace LSV
noncomputable section

set_option maxHeartbeats 1800000 in
/-- Product with a bounded weak multiplier. Neither the density nor its
weak derivative is bounded. The mixed integrability uB is necessary and
is the term estimated by Cauchy--Schwarz/weighted moments in the book. -/
theorem weak_product_bounded_multiplier
    (u U b B : (ℝ × ℝ) → ℝ)
    (hu : Integrable u volume) (hU : Integrable U volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (C : ℝ) (hbound : ∀ᵐ z ∂volume, |b z| ≤ C)
    (huB : Integrable (fun z => u z*B z) volume) (v : ℝ × ℝ)
    (hwu : ∀ φ : smoothCompactTests, (∫ z, U z*φ z) = -(∫ z, u z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z)) :
    ∀ φ : smoothCompactTests, (∫ z, (U z*b z+u z*B z)*φ z) =
      -(∫ z, (u z*b z)*smoothTestDerivative v φ z) := by
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let T := fun n z => weakCut (ε n) (u z)
  let G := fun n z => weakCutDeriv (ε n) (u z)*U z
  have hTi (n : ℕ) : Integrable (T n) volume := (weakCut_integrable u U hu hU (ε n) (hε n)).1
  have hGi (n : ℕ) : Integrable (G n) volume := (weakCut_integrable u U hu hU (ε n) (hε n)).2
  have hTb (n : ℕ) : ∀ᵐ z ∂volume, ‖T n z‖ ≤ 1+1/ε n :=
    ae_of_all _ (fun z => (weakCut_bounds (ε n) (hε n) (u z)).2)
  have hbb : ∀ᵐ z ∂volume, ‖b z‖ ≤ C := by simpa only [Real.norm_eq_abs] using hbound
  have hb2 : Integrable (fun z => (b z)^2) volume := by
    simpa only [Pi.mul_apply,pow_two] using hb.mul_bdd hb.aestronglyMeasurable hbb
  have hbB := hB.bdd_mul hb.aestronglyMeasurable hbb
  have hUb := hU.mul_bdd hb.aestronglyMeasurable hbb
  have hub := hu.mul_bdd hb.aestronglyMeasurable hbb
  have hT2 (n : ℕ) : Integrable (fun z => (T n z)^2) volume := by
    simpa only [Pi.mul_apply,pow_two] using (hTi n).mul_bdd (hTi n).aestronglyMeasurable (hTb n)
  have hTG (n : ℕ) : Integrable (fun z => T n z*G n z) volume :=
    (hGi n).bdd_mul (hTi n).aestronglyMeasurable (hTb n)
  have hTB (n : ℕ) : Integrable (fun z => T n z*B z) volume := by
    apply huB.abs.mono' ((hTi n).aestronglyMeasurable.mul hB.aestronglyMeasurable)
    exact ae_of_all _ (fun z => by
      simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (weakCut_bounds (ε n) (hε n) (u z)).1 (abs_nonneg _))
  have hbG (n : ℕ) := (hGi n).bdd_mul hb.aestronglyMeasurable hbb
  have hTbI (n : ℕ) := (hTi n).mul_bdd hb.aestronglyMeasurable hbb
  have hwT (n : ℕ) := weak_scalar_composition u U hu hU v hwu
    (weakCut (ε n)) (weakCutDeriv (ε n)) (weakCut_hasDerivAt (ε n) (hε n))
    (weakCutDeriv_continuous (ε n) (hε n)) 1 zero_le_one
    (weakCutDeriv_bound (ε n) (hε n))
  have hw (n : ℕ) := weak_product_rule (T n) (G n) b B
    (hTi n) (hGi n) hb hB (hT2 n) hb2 (hTG n) hbB (hTB n) (hbG n) (hTbI n) v (hwT n) hwb
  apply weak_identity_dominated_limit
    (fun n z => T n z*b z) (fun n z => G n z*b z+T n z*B z)
    (fun z => u z*b z) (fun z => U z*b z+u z*B z)
    (fun z => |u z*b z|) (fun z => |U z*b z|+|u z*B z|)
    (fun n => (hTi n).aestronglyMeasurable.mul hb.aestronglyMeasurable)
    (fun n => ((hGi n).aestronglyMeasurable.mul hb.aestronglyMeasurable).add
      ((hTi n).aestronglyMeasurable.mul hB.aestronglyMeasurable))
    hub.abs (hUb.abs.add huB.abs)
  · intro n
    exact ae_of_all _ (fun z => by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (weakCut_bounds (ε n) (hε n) (u z)).1 (abs_nonneg _))
  · intro n
    exact ae_of_all _ (fun z => by
      have h1 := weakCutDeriv_bound (ε n) (hε n) (u z)
      have h2 := (weakCut_bounds (ε n) (hε n) (u z)).1
      change |(weakCutDeriv (ε n) (u z)*U z)*b z+weakCut (ε n) (u z)*B z| ≤ _
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [abs_mul]
        have hh := mul_le_mul_of_nonneg_right h1 (mul_nonneg (abs_nonneg (U z)) (abs_nonneg (b z)))
        simpa only [one_mul,mul_assoc] using hh
      · simpa only [abs_mul] using mul_le_mul_of_nonneg_right h2 (abs_nonneg (B z)))
  · exact ae_of_all _ (fun z => (weakCut_tendsto (u z)).mul_const (b z))
  · exact ae_of_all _ (fun z => by
      have hh := (((weakCutDeriv_tendsto (u z)).mul_const (U z)).mul_const (b z)).add
        ((weakCut_tendsto (u z)).mul_const (B z))
      simpa only [one_mul] using hh)
  · exact hw

set_option maxHeartbeats 1400000 in
/-- General L1 weak product rule with precisely the three integrable
products uv, uDv, vDu. Neither factor is assumed bounded or smooth.
Both truncation levels are removed by actual dominated convergence. -/
theorem weak_product_integrable
    (u U b B : (ℝ × ℝ) → ℝ)
    (hu : Integrable u volume) (hU : Integrable U volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (hub : Integrable (fun z => u z*b z) volume)
    (huB : Integrable (fun z => u z*B z) volume)
    (hUb : Integrable (fun z => U z*b z) volume) (v : ℝ × ℝ)
    (hwu : ∀ φ : smoothCompactTests, (∫ z, U z*φ z) = -(∫ z, u z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative (fun z => u z*b z) (fun z => U z*b z+u z*B z) v := by
  refine ⟨hub.locallyIntegrable,(hUb.add huB).locallyIntegrable,?_⟩
  let ε := fun n : ℕ => 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  let T := fun n z => weakCut (ε n) (b z)
  let G := fun n z => weakCutDeriv (ε n) (b z)*B z
  have hTi (n : ℕ) : Integrable (T n) volume := (weakCut_integrable b B hb hB (ε n) (hε n)).1
  have hGi (n : ℕ) : Integrable (G n) volume := (weakCut_integrable b B hb hB (ε n) (hε n)).2
  have huG (n : ℕ) : Integrable (fun z => u z*G n z) volume := by
    apply huB.abs.mono' (hu.aestronglyMeasurable.mul (hGi n).aestronglyMeasurable)
    exact ae_of_all _ (fun z => by
      change |u z*(weakCutDeriv (ε n) (b z)*B z)| ≤ _
      simp only [abs_mul,Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_right (weakCutDeriv_bound (ε n) (hε n) (b z)) (mul_nonneg (abs_nonneg (u z)) (abs_nonneg (B z)))
      simpa only [one_mul,mul_assoc,mul_left_comm] using hh)
  have hwT (n : ℕ) := weak_scalar_composition b B hb hB v hwb
    (weakCut (ε n)) (weakCutDeriv (ε n)) (weakCut_hasDerivAt (ε n) (hε n))
    (weakCutDeriv_continuous (ε n) (hε n)) 1 zero_le_one (weakCutDeriv_bound (ε n) (hε n))
  have hw (n : ℕ) := weak_product_bounded_multiplier u U (T n) (G n) hu hU (hTi n) (hGi n)
    (1+1/ε n) (ae_of_all _ (fun z => (weakCut_bounds (ε n) (hε n) (b z)).2))
    (huG n) v hwu (hwT n)
  apply weak_identity_dominated_limit
    (fun n z => u z*T n z) (fun n z => U z*T n z+u z*G n z)
    (fun z => u z*b z) (fun z => U z*b z+u z*B z)
    (fun z => |u z*b z|) (fun z => |U z*b z|+|u z*B z|)
    (fun n => hu.aestronglyMeasurable.mul (hTi n).aestronglyMeasurable)
    (fun n => (hU.aestronglyMeasurable.mul (hTi n).aestronglyMeasurable).add
      (hu.aestronglyMeasurable.mul (hGi n).aestronglyMeasurable))
    hub.abs (hUb.abs.add huB.abs)
  · intro n
    exact ae_of_all _ (fun z => by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (weakCut_bounds (ε n) (hε n) (b z)).1 (abs_nonneg _))
  · intro n
    exact ae_of_all _ (fun z => by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simp only [abs_mul]
        exact mul_le_mul_of_nonneg_left (weakCut_bounds (ε n) (hε n) (b z)).1 (abs_nonneg _)
      · change |u z*(weakCutDeriv (ε n) (b z)*B z)| ≤ _
        simp only [abs_mul]
        have hh := mul_le_mul_of_nonneg_right (weakCutDeriv_bound (ε n) (hε n) (b z)) (mul_nonneg (abs_nonneg (u z)) (abs_nonneg (B z)))
        simpa only [one_mul,mul_assoc,mul_left_comm] using hh)
  · exact ae_of_all _ (fun z => (weakCut_tendsto (b z)).const_mul (u z))
  · exact ae_of_all _ (fun z => by
      have hh := ((weakCut_tendsto (b z)).const_mul (U z)).add
        (((weakCutDeriv_tendsto (b z)).mul_const (B z)).const_mul (u z))
      simpa only [one_mul] using hh)
  · exact hw

/-- H1 specialization: all mixed integrability is deduced by Holder with
exponents exactly 2 and 2, rather than imposed separately. On a compact
localization this is the product step used for sqrt(p) and M^(-1/2). -/
theorem weak_product_H1
    (u U b B : (ℝ × ℝ) → ℝ)
    (hu : Integrable u volume) (hU : Integrable U volume)
    (hb : Integrable b volume) (hB : Integrable B volume)
    (hu2 : MemLp u 2 volume) (hU2 : MemLp U 2 volume)
    (hb2 : MemLp b 2 volume) (hB2 : MemLp B 2 volume) (v : ℝ × ℝ)
    (hwu : ∀ φ : smoothCompactTests, (∫ z, U z*φ z) = -(∫ z, u z*smoothTestDerivative v φ z))
    (hwb : ∀ φ : smoothCompactTests, (∫ z, B z*φ z) = -(∫ z, b z*smoothTestDerivative v φ z)) :
    HasWeakDirectionalDerivative (fun z => u z*b z) (fun z => U z*b z+u z*B z) v := by
  exact weak_product_integrable u U b B hu hU hb hB
    (hu2.integrable_mul hb2) (hu2.integrable_mul hB2) (hU2.integrable_mul hb2) v hwu hwb
end
end LSV
