import LSV.PlanarCellC3
import LSV.SpatialGaussianLocalizedC3Bounds
import LSV.SpatialC2JetLocality

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Entries of the outer product of the averaged drift with itself.
They account for the distinction between covariance and raw second moment. -/
def planarDriftSquareCovariance (b : Fin 2 → (ℝ × ℝ) → ℝ) :
    Fin 3 → (ℝ × ℝ) → ℝ :=
  ![fun x => b 0 x * b 0 x, fun x => b 0 x * b 1 x, fun x => b 1 x * b 1 x]

theorem planarDriftSquareCovariance_contDiff (b : Fin 2 → (ℝ × ℝ) → ℝ)
    (hb : ∀i, ContDiff ℝ 3 (b i)) (i : Fin 3) :
    ContDiff ℝ 3 (planarDriftSquareCovariance b i) := by
  fin_cases i
  · exact (hb 0).mul (hb 0)
  · exact (hb 0).mul (hb 1)
  · exact (hb 1).mul (hb 1)

/-- Uniform spatial control of the additional adjoint term of order h². -/
theorem planarDriftSquareAdjoint_bound (b : Fin 2 → (ℝ × ℝ) → ℝ)
    (p : (ℝ × ℝ) → ℝ) (K B : ℝ)
    (hb : ∀i, ContDiff ℝ 3 (b i)) (hp : ContDiff ℝ 3 p)
    (hbj : ∀i j x, SpatialC1BoundAt (spatialTestJet (b i) j) x K)
    (hpj : ∀j x, SpatialC1BoundAt (spatialTestJet p j) x B) (x : ℝ × ℝ) :
    |spatialAdjointDensity (fun _ _ => 0) (planarDriftSquareCovariance b) p x| ≤
      128*K*K*B := by
  have hq (i : Fin 3) (j : Fin 6) :
      SpatialC1BoundAt (spatialTestJet (planarDriftSquareCovariance b i) j) x (8*K*K) := by
    fin_cases i
    · exact spatialTestJet_product_C1_bound _ _ ((hb 0).of_le (by norm_num))
        ((hb 0).of_le (by norm_num)) x K K (fun k => hbj 0 k x) (fun k => hbj 0 k x) j
    · exact spatialTestJet_product_C1_bound _ _ ((hb 0).of_le (by norm_num))
        ((hb 1).of_le (by norm_num)) x K K (fun k => hbj 0 k x) (fun k => hbj 1 k x) j
    · exact spatialTestJet_product_C1_bound _ _ ((hb 1).of_le (by norm_num))
        ((hb 1).of_le (by norm_num)) x K K (fun k => hbj 1 k x) (fun k => hbj 1 k x) j
  have h (i : Fin 3) (j : Fin 6) := abs_le.mp (by
    simpa only [Real.norm_eq_abs] using
      (spatialTestJet_product_C1_bound (planarDriftSquareCovariance b i) p
        ((planarDriftSquareCovariance_contDiff b hb i).of_le (by norm_num))
        (hp.of_le (by norm_num)) x (8*K*K) B (hq i) (fun k => hpj k x) j).value_bound :
    |spatialTestJet (fun y => planarDriftSquareCovariance b i y*p y) j x| ≤ 8*(8*K*K)*B)
  unfold spatialAdjointDensity
  simp only [zero_mul]
  have hx : partialX (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 := by simp [partialX]
  have hy : partialY (fun _ : ℝ × ℝ => (0 : ℝ)) x = 0 := by simp [partialY]
  rw [hx,hy]
  change |-(0:ℝ)-0+
      spatialTestJet (fun y => planarDriftSquareCovariance b 0 y*p y) 3 x/2+
      spatialTestJet (fun y => planarDriftSquareCovariance b 1 y*p y) 4 x+
      spatialTestJet (fun y => planarDriftSquareCovariance b 2 y*p y) 5 x/2| ≤ _
  apply abs_le.mpr
  constructor <;>
    nlinarith only [(h 0 3).1,(h 0 3).2,(h 1 4).1,(h 1 4).2,(h 2 5).1,(h 2 5).2]

end
end LSV
