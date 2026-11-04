import LSV.PlanarPathMartingaleLimitData
import LSV.PlanarPathCoefficientIntegralFrozen

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Spatial continuity is not needed for continuity in time of the
primitive along a fixed path; Borel measurability and the bounded budget suffice. -/
theorem planarPathCoefficientIntegral_continuous_time
    (c : ℝ×(ℝ×ℝ)→ℝ) (hc : Measurable c) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀z,‖c (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t : Icc (0:ℝ) T=>planarPathCoefficientIntegral c T hT t f) := by
  apply LipschitzWith.continuous (K:=⟨K,hK⟩)
  apply LipschitzWith.of_dist_le_mul
  intro t s
  change |planarPathCoefficientIntegral c T hT t f-
    planarPathCoefficientIntegral c T hT s f|≤K*|t.1-s.1|
  exact planarPathCoefficientIntegral_time_bound c hc K hb T hT s t s.2.1 t.2.1 f

namespace PlanarCoefficientField

theorem pathCompensated_continuous_time (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K) (hb : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (i : Fin 2) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t=>d.pathCompensated T hT i t f) :=
  (((planarPathCoordinate_continuous i).comp f.continuous).sub continuous_const).sub
    (planarPathCoefficientIntegral_continuous_time _ (d.drift_measurable i) K hK
      (hb.mono (fun s hs=>hs i)) T hT f)

theorem pathCovariance_continuous_time (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K) (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (k : Fin 3) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t=>d.pathCovariance T hT k t f) :=
  planarPathCoefficientIntegral_continuous_time _ (d.covariance_measurable k) K hK
    (hb.mono (fun s hs=>hs k)) T hT f

theorem pathProductCompensated_continuous_time (d : PlanarCoefficientField)
    (K : ℝ) (hK : 0≤K)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (i j : Fin 2) (k : Fin 3) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    Continuous (fun t=>d.pathProductCompensated T hT i j k t f) :=
  ((d.pathCompensated_continuous_time K hK hbd T hT i f).mul
    (d.pathCompensated_continuous_time K hK hbd T hT j f)).sub
    (d.pathCovariance_continuous_time K hK hbc T hT k f)

theorem pathCompensated_zero (d : PlanarCoefficientField)
    (T : ℝ) (hT : 0≤T) (i : Fin 2) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    d.pathCompensated T hT i ⟨0,⟨le_rfl,hT⟩⟩ f=0 := by
  simp [pathCompensated,planarPathCoefficientIntegral]

theorem pathCovariance_zero (d : PlanarCoefficientField)
    (T : ℝ) (hT : 0≤T) (k : Fin 3) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    d.pathCovariance T hT k ⟨0,⟨le_rfl,hT⟩⟩ f=0 := by
  simp [pathCovariance,planarPathCoefficientIntegral]

theorem pathProductCompensated_zero (d : PlanarCoefficientField)
    (T : ℝ) (hT : 0≤T) (i j : Fin 2) (k : Fin 3) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) :
    d.pathProductCompensated T hT i j k ⟨0,⟨le_rfl,hT⟩⟩ f=0 := by
  simp [pathProductCompensated,d.pathCompensated_zero,d.pathCovariance_zero]

end PlanarCoefficientField
end
end LSV
