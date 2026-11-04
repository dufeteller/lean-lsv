import LSV.PlanarPathMartingaleLimitIdentities
import LSV.PlanarPathMartingaleIdentification
import LSV.PlanarPathMartingaleTime

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The five genuine martingale properties on the natural planar path
filtration. This is a conclusion of the Euler construction below. -/
def PathCovarianceMartingales (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) : Prop :=
  (∀i : Fin 2,Martingale (d.pathCompensated T hT i) (planarNaturalPathFiltration T)
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ))) ∧
  Martingale (d.pathProductCompensated T hT 0 0 0) (planarNaturalPathFiltration T)
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
  Martingale (d.pathProductCompensated T hT 0 1 1) (planarNaturalPathFiltration T)
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) ∧
  Martingale (d.pathProductCompensated T hT 1 1 2) (planarNaturalPathFiltration T)
    (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ))

section Bounds
variable (d : PlanarCoefficientField) (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
include hε hK hT hbd hLd hbc hLc hell

/-- Every subsequential path limit of the genuine Euler laws satisfies
all five martingale identities, with the original time-integrated
coefficients. No moment of μ₀ or time continuity is assumed. -/
theorem euler_limit_covariance_martingales (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (σ : ℕ→ℕ) (hσ : StrictMono σ) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (hp : Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀)
      atTop (𝓝 P)) : d.PathCovarianceMartingales T hT.le P := by
  let C:=48*Real.exp (K*(Real.sqrt T+1/2))
  have hC : 0≤C:=by dsimp [C]; positivity
  have hmP (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1)) :=
    planarContinuousPath_fourth_moment_limit P _ hp C v (fun n=>
      d.eulerContinuousLaw_coordinate_fourth ε K (planarEulerMesh T (σ n)) T hε hK
        (planarEulerMesh_pos T hT (σ n)) hbd hbc hell μ₀ v hv (σ n+1)
        (planarEulerMesh_covers T (σ n)).ge)
  have hm (i : Fin 2) (t : Icc (0:ℝ) T) :
      (∫⁻f,ENNReal.ofReal ((planarPathCoordinate i (f t)-
        planarPathCoordinate i (f ⟨0,⟨le_rfl,hT.le⟩⟩))^4)
        ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal (C*T^2) := by
    have hb : C*t.1^2≤C*T^2:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ t.2.1 t.2.2 2) hC
    have he (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1)):=
      (hmP v hv ⟨0,⟨le_rfl,hT.le⟩⟩ t).trans
        (ENNReal.ofReal_le_ofReal (by simpa only [sub_zero] using hb))
    fin_cases i
    · simpa [planarPathCoordinate] using he (1,0) (Or.inl rfl)
    · simpa [planarPathCoordinate] using he (0,1) (Or.inr rfl)
  exact d.path_covariance_martingales_of_past_tests K hK L hbd hLd hbc hLc T hT.le P
    (C*T^2) (by positivity) hm
    (d.euler_limit_past_martingale_identities ε K T hε hK hT L hbd hLd hbc hLc hell
      μ₀ σ hσ P hp)

/-- Construction of a continuous martingale law from a Borel, uniformly
bounded spatially Lipschitz elliptic field and an arbitrary initial law.
The marginal laws at positive times are not prescribed by this theorem. -/
theorem euler_exists_martingale_limit (μ₀ : ProbabilityMeasure (ℝ×ℝ)) :
    ∃P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ),∃σ : ℕ→ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.eulerContinuousLaw T (σ n+1) (planarEulerMesh T (σ n)) μ₀)
        atTop (𝓝 P) ∧
      P.map (fun f=>f ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      d.PathCovarianceMartingales T hT.le P ∧
      (∀v : ℝ×ℝ,v=(1,0) ∨ v=(0,1) → ∀s t : Icc (0:ℝ) T,
        (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
          (v.1*(f s).1+v.2*(f s).2))^4)
          ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
          ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2)) := by
  obtain ⟨P,σ,hσ,hlim,hinit,hm⟩:=d.euler_exists_continuous_path_limit ε K T hε hK hT
    hbd hbc hell μ₀
  exact ⟨P,σ,hσ,hlim,hinit,
    d.euler_limit_covariance_martingales ε K T hε hK hT L hbd hLd hbc hLc hell μ₀ σ hσ P hlim,hm⟩

end Bounds
end PlanarCoefficientField
end
end LSV
