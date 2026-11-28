import LSV.PlanarPolynomialGenerator
import LSV.ElementaryMartingaleProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace LSV
noncomputable section

theorem planarPathCoordinate_abs_le_norm (i:Fin 2) (z:ℝ×ℝ) :
    |planarPathCoordinate i z|≤‖z‖ := by
  fin_cases i
  · change |z.1|≤‖z‖
    exact norm_fst_le z
  · change |z.2|≤‖z‖
    exact norm_snd_le z

namespace PlanarCoefficientField

/-- The product generator compensated and centered at the actual random
initial coordinates. Integrability of those initial coordinates is not built in. -/
def pathCenteredProductGeneratorCompensated (c:PlanarCoefficientField) (T:ℝ) (hT:0≤T)
    (i j:Fin 2) (t:Icc (0:ℝ) T) (u:C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  c.pathGeneratorCompensated (fun z=>planarPathCoordinate i z*planarPathCoordinate j z) T hT t u-
    planarPathCoordinate i (u ⟨0,le_rfl,hT⟩)*c.pathCompensated T hT j t u-
    planarPathCoordinate j (u ⟨0,le_rfl,hT⟩)*c.pathCompensated T hT i t u

/-- Before a spatial exit, truncating the initial multiplier changes
nothing. On paths starting outside, both compensated coordinates stop at zero. -/
theorem clippedInitial_mul_stoppedCompensated (c:PlanarCoefficientField)
    (T:ℝ) (hT:0≤T) (R:ℝ) (i j:Fin 2) (t:Icc (0:ℝ) T)
    (u:C(Icc (0:ℝ) T,ℝ×ℝ)) :
    clip R (planarPathCoordinate i (u ⟨0,le_rfl,hT⟩))*
        c.pathCompensated T hT j (min t (planarPathExit T hT R u)) u=
      planarPathCoordinate i (u ⟨0,le_rfl,hT⟩)*
        c.pathCompensated T hT j (min t (planarPathExit T hT R u)) u := by
  by_cases h0:‖u ⟨0,le_rfl,hT⟩‖<R
  · rw [clip_eq R _ ((planarPathCoordinate_abs_le_norm i _).trans h0.le)]
  · have he:=planarPathExit_zero_of_initial_ge T hT R u (le_of_not_gt h0)
    have hmin:min t (planarPathExit T hT R u)=(⟨0,le_rfl,hT⟩:Icc (0:ℝ) T) := by
      rw [he,min_eq_right (show (⟨0,le_rfl,hT⟩:Icc (0:ℝ) T)≤t from t.2.1)]
    rw [hmin,c.pathCompensated_zero,mul_zero,mul_zero]

end PlanarCoefficientField
namespace OriginalLSVCoefficientValues

theorem planar_centered_product_stopped_continuous_of_compact_budgets
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (n:ℕ) (i j:Fin 2) :
    ∀ᵐu∂(P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)),Continuous
      (fun t=>c.pathCenteredProductGeneratorCompensated d.T hT.le i j
        (min t (planarPathExit d.T hT.le (n:ℝ) u)) u) := by
  have hp:=d.planar_smooth_generator_stopped_continuous_of_compact_budgets hT c P hi
    (fun z=>planarPathCoordinate i z*planarPathCoordinate j z)
      ((planarPathCoordinate_smooth i).mul (planarPathCoordinate_smooth j)) n
  have hiC:=d.planar_smooth_generator_stopped_continuous_of_compact_budgets hT c P hi
    (planarPathCoordinate i) (planarPathCoordinate_smooth i) n
  have hjC:=d.planar_smooth_generator_stopped_continuous_of_compact_budgets hT c P hi
    (planarPathCoordinate j) (planarPathCoordinate_smooth j) n
  rw [c.pathGeneratorCompensated_coordinate] at hiC hjC
  filter_upwards [hp,hiC,hjC] with u hu hiu hju
  exact (hu.sub (hju.const_mul (planarPathCoordinate i (u ⟨0,le_rfl,hT.le⟩)))).sub
    (hiu.const_mul (planarPathCoordinate j (u ⟨0,le_rfl,hT.le⟩)))

/-- The centered raw product is a genuine martingale at every spatial
localization. Its initial random multipliers are handled by exact bounded
truncations; no initial coordinate moment is assumed. -/
theorem planar_centered_product_stopped_martingale_of_compact_tests
    (d:OriginalLSVCoefficientValues) (hT:0<d.T) (c:PlanarCoefficientField)
    (P:ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ×ℝ))
    (hi:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Integrable (c.generator ψ) ((compactTimeMeasure d.T)⊗ₘ narrowContinuousKernel
        (planarPathMarginal d.T hT.le P) (planarPathMarginal_continuous d.T hT.le P)))
    (hM:∀ψ:ℝ×ℝ→ℝ,ContDiff ℝ ∞ ψ→HasCompactSupport ψ→
      Martingale (c.pathGeneratorCompensated ψ d.T hT.le) (planarNaturalPathFiltration d.T)
        (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)))
    (n:ℕ) (i j:Fin 2) :
    Martingale (fun t u=>c.pathCenteredProductGeneratorCompensated d.T hT.le i j
      (min t (planarPathExit d.T hT.le (n:ℝ) u)) u)
      (relativeCompletedFiltration (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ))
        (planarNaturalPathFiltration d.T)) (P:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ)) := by
  let μ:Measure C(Icc (0:ℝ) d.T,ℝ×ℝ):=P
  let ℱ:=relativeCompletedFiltration μ (planarNaturalPathFiltration d.T)
  let t0:Icc (0:ℝ) d.T:=⟨0,le_rfl,hT.le⟩
  let τ:=planarPathExit d.T hT.le (n:ℝ)
  let M:=fun (k:Fin 2) t u=>c.pathCompensated d.T hT.le k (min t (τ u)) u
  let A:=fun (k:Fin 2) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ))=>clip (n:ℝ) (planarPathCoordinate k (u t0))
  have hMk (k:Fin 2) : Martingale (M k) ℱ μ := by
    have hh:=d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P hi hM
      (planarPathCoordinate k) (planarPathCoordinate_smooth k) n
    rwa [c.pathGeneratorCompensated_coordinate] at hh
  have hA (k:Fin 2) : StronglyMeasurable[ℱ t0] (A k) := by
    apply StronglyMeasurable.mono _ (le_relativeCompletedFiltration μ (planarNaturalPathFiltration d.T) t0)
    apply planarPathPast_stronglyMeasurable t0
    · exact (continuous_clip (n:ℝ)).comp ((planarPathCoordinate_continuous k).comp
        (by fun_prop))
    · intro u v hv
      change clip (n:ℝ) (planarPathCoordinate k (u t0))=clip (n:ℝ) (planarPathCoordinate k (v t0))
      rw [hv t0 le_rfl]
  have hAb (k:Fin 2) (u:C(Icc (0:ℝ) d.T,ℝ×ℝ)) : ‖A k u‖≤(n:ℝ) :=
    clip_abs_le _ _ (Nat.cast_nonneg n)
  have hMul (k l:Fin 2) : Martingale (fun t u=>A k u*M l t u) ℱ μ := by
    have hz : ∀t≤t0,∀u,M l t u=0 := by
      intro t ht u
      have he:t=t0:=le_antisymm ht (show t0≤t from t.2.1)
      dsimp only [M]
      rw [he,min_eq_left (show t0≤τ u from (τ u).2.1),c.pathCompensated_zero]
    exact martingale_mul_after_zero μ ℱ (M l) (hMk l) t0 hz (A k) (hA k)
      (fun t=>((hMk l).integrable t).bdd_mul ((hA k).mono (ℱ.le t0)).aestronglyMeasurable
        (ae_of_all _ (hAb k)))
  have hR:=d.planar_smooth_generator_stopped_martingale_of_compact_tests hT c P hi hM
    (fun z=>planarPathCoordinate i z*planarPathCoordinate j z)
    ((planarPathCoordinate_smooth i).mul (planarPathCoordinate_smooth j)) n
  have hQ:=(hR.sub (hMul i j)).sub (hMul j i)
  have he : ((fun t u=>c.pathGeneratorCompensated
      (fun z=>planarPathCoordinate i z*planarPathCoordinate j z) d.T hT.le (min t (τ u)) u)-
      (fun t u=>A i u*M j t u))-(fun t u=>A j u*M i t u)=
      (fun t u=>c.pathCenteredProductGeneratorCompensated d.T hT.le i j (min t (τ u)) u) := by
    funext t u
    dsimp only [Pi.sub_apply,A,M,t0,PlanarCoefficientField.pathCenteredProductGeneratorCompensated]
    rw [c.clippedInitial_mul_stoppedCompensated,c.clippedInitial_mul_stoppedCompensated]
  rwa [he] at hQ

end OriginalLSVCoefficientValues
end
end LSV
