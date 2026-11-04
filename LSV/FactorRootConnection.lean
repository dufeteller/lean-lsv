import LSV.CalibratedWeakDissipation
import LSV.RootGradientMoments

open MeasureTheory Set
namespace LSV
noncomputable section

/-- The factor dissipation supplies the r-moment of the root's candidate
weak derivative with exactly the inverse exponent 2r/(2-r). This theorem
constructs the ordinary weak derivative and its score first; the weak root
chain identity itself still requires the separate Sobolev-composition step. -/
theorem factor_dissipation_root_candidate
    (p η : (ℝ × ℝ) → ℝ) (r : ℝ) (hr : 1 < r) (hr2 : r < 2)
    (hp : Integrable p volume) (hp0 : ∀ᵐ z ∂volume, 0 ≤ p z)
    (hη : ∀ z, 0 < η z)
    (hweight : Integrable (fun z => p z/(η z)^2) volume)
    (hM : Integrable (fun z => p z*(η z)^(-2*(r/(2-r)))) volume)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ z, p z*smoothTestDerivative (0,1) φ z)-
        (∫ z, (p z/(η z)^2)*(φ z)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      (∀ φ : smoothCompactTests, (∫ z, D z*φ z) =
        -(∫ z, p z*smoothTestDerivative (0,1) φ z)) ∧
      (∀ z, p z = 0 → D z = 0) ∧
      Integrable (fun z => |rootGradient (1/r) (p z) (D z)|^r) volume := by
  obtain ⟨D,hDi,hE,hD,hzero,he⟩ := factor_weak_dissipation p η hp hp0 hweight hb
  have hscore (z : ℝ × ℝ) : D z = p z*(D z/p z) := weak_score_identity _ _ (hzero z)
  have hEi : Integrable (fun z => p z*(η z)^2*(D z/p z)^2) volume := by
    apply hE.congr
    exact ae_of_all _ (fun z => by
      by_cases hz : p z = 0
      · simp [hz,hzero z hz]
      · field_simp
        <;> ring)
  have hMi : Integrable (fun z => p z*((η z)^2)^(-(r/(2-r)))) volume := by
    apply hM.congr
    exact ae_of_all _ (fun z => by
      change p z*(η z)^(-2*(r/(2-r))) = p z*((η z)^2)^(-(r/(2-r)))
      congr 1
      rw [← Real.rpow_natCast (η z) 2, ← Real.rpow_mul (hη z).le]
      congr 1
      ring)
  have hsi := integrable_weighted_score_power p (fun z => (η z)^2) (fun z => D z/p z) r
    (by linarith) hr2 hp0 (ae_of_all _ (fun z => sq_pos_of_pos (hη z))) hEi hMi
  exact ⟨D,hDi,hD,hzero,integrable_rootGradient_power p (fun z => D z/p z) D r hr hp0
    (ae_of_all _ hscore) hsi⟩
end
end LSV
