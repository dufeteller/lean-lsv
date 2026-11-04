import LSV.PlanarPathCoefficientIntegral
import LSV.PlanarNaturalPathFiltration
import LSV.ScalarPathCompensated
import LSV.ScalarPathBracketTime
import LSV.PlanarContinuousPathLimit

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BoundedContinuousFunction
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- The two physical coordinates, with the same indexing as the drift. -/
def planarPathCoordinate (i : Fin 2) (z : ℝ×ℝ) : ℝ := if i=0 then z.1 else z.2

theorem planarPathCoordinate_continuous (i : Fin 2) : Continuous (planarPathCoordinate i) := by
  unfold planarPathCoordinate
  split_ifs <;> fun_prop

theorem planarPathCoefficientIntegral_past (c : ℝ×(ℝ×ℝ)→ℝ)
    (T : ℝ) (hT : 0≤T) (t : Icc (0:ℝ) T) :
    PlanarPathPast t (planarPathCoefficientIntegral c T hT t) := by
  intro z w hw
  unfold planarPathCoefficientIntegral
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have he:=scalarTimeClamp_value T hT s ⟨hs.1.le,hs.2.trans t.2.2⟩
  rw [hw (scalarTimeClamp T hT s) (by rw [he]; exact hs.2)]

namespace PlanarCoefficientField

def pathCompensated (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (i : Fin 2) (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  planarPathCoordinate i (f t)-planarPathCoordinate i (f ⟨0,⟨le_rfl,hT⟩⟩)-
    planarPathCoefficientIntegral (d.drift i) T hT t f

def pathCovariance (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (k : Fin 3) (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  planarPathCoefficientIntegral (d.covariance k) T hT t f

def pathProductCompensated (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (i j : Fin 2) (k : Fin 3) (t : Icc (0:ℝ) T) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : ℝ :=
  d.pathCompensated T hT i t f*d.pathCompensated T hT j t f-d.pathCovariance T hT k t f

theorem pathCompensated_continuous (d : PlanarCoefficientField) (K : ℝ) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hL : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (T : ℝ) (hT : 0≤T) (i : Fin 2) (t : Icc (0:ℝ) T) :
    Continuous (d.pathCompensated T hT i t) := by
  exact (((planarPathCoordinate_continuous i).comp (by fun_prop)).sub
    ((planarPathCoordinate_continuous i).comp (by fun_prop))).sub
      (d.path_drift_integral_continuous K L hb hL T hT t t.2.1 i)

theorem pathCovariance_continuous (d : PlanarCoefficientField) (K : ℝ) (L : ℝ≥0)
    (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hL : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (T : ℝ) (hT : 0≤T) (k : Fin 3) (t : Icc (0:ℝ) T) :
    Continuous (d.pathCovariance T hT k t) :=
  d.path_covariance_integral_continuous K L hb hL T hT t t.2.1 k

theorem pathProductCompensated_continuous (d : PlanarCoefficientField) (K : ℝ) (L : ℝ≥0)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hLd : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.drift i (s,z)))
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hLc : ∀ᵐs∂volume,∀i,LipschitzWith L (fun z=>d.covariance i (s,z)))
    (T : ℝ) (hT : 0≤T) (i j : Fin 2) (k : Fin 3) (t : Icc (0:ℝ) T) :
    Continuous (d.pathProductCompensated T hT i j k t) :=
  ((d.pathCompensated_continuous K L hbd hLd T hT i t).mul
    (d.pathCompensated_continuous K L hbd hLd T hT j t)).sub
    (d.pathCovariance_continuous K L hbc hLc T hT k t)

theorem pathCompensated_past (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (i : Fin 2) (t : Icc (0:ℝ) T) : PlanarPathPast t (d.pathCompensated T hT i t) := by
  intro z w hw
  unfold pathCompensated
  rw [hw t le_rfl,hw ⟨0,⟨le_rfl,hT⟩⟩ t.2.1,
    planarPathCoefficientIntegral_past (d.drift i) T hT t z w hw]

theorem pathCovariance_past (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (k : Fin 3) (t : Icc (0:ℝ) T) : PlanarPathPast t (d.pathCovariance T hT k t) :=
  planarPathCoefficientIntegral_past (d.covariance k) T hT t

theorem pathProductCompensated_past (d : PlanarCoefficientField) (T : ℝ) (hT : 0≤T)
    (i j : Fin 2) (k : Fin 3) (t : Icc (0:ℝ) T) :
    PlanarPathPast t (d.pathProductCompensated T hT i j k t) := by
  intro z w hw
  unfold pathProductCompensated
  rw [d.pathCompensated_past T hT i t z w hw,d.pathCompensated_past T hT j t z w hw,
    d.pathCovariance_past T hT k t z w hw]

theorem pathCovariance_bound (d : PlanarCoefficientField) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (k : Fin 3) (t : Icc (0:ℝ) T)
    (f : C(Icc (0:ℝ) T,ℝ×ℝ)) : |d.pathCovariance T hT k t f|≤T*K :=
  (planarPathCoefficientIntegral_bound _ K (hb.mono (fun s hs=>hs k)) T hT t t.2.1 f).trans
    (mul_le_mul_of_nonneg_right t.2.2 hK)

/-- The compensated-coordinate fourth moment is a consequence of an
increment moment and a bounded drift primitive, never an initial-position moment. -/
theorem pathCompensated_fourth_bound (d : PlanarCoefficientField) (K : ℝ) (hK : 0≤K)
    (hb : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (T : ℝ) (hT : 0≤T) (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ))
    (i : Fin 2) (t : Icc (0:ℝ) T)
    (hc : Continuous (planarPathCoefficientIntegral (d.drift i) T hT t))
    (C : ℝ) (hC : 0≤C)
    (hm : (∫⁻f,ENNReal.ofReal ((planarPathCoordinate i (f t)-
      planarPathCoordinate i (f ⟨0,⟨le_rfl,hT⟩⟩))^4)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal C) :
    (∫⁻f,ENNReal.ofReal ((d.pathCompensated T hT i t f)^4)
      ∂(P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤ENNReal.ofReal (8*(C+(T*K)^4)) := by
  have hx : Measurable (fun f : C(Icc (0:ℝ) T,ℝ×ℝ)=>
    planarPathCoordinate i (f t)-planarPathCoordinate i (f ⟨0,⟨le_rfl,hT⟩⟩)):=
    (((planarPathCoordinate_continuous i).comp (by fun_prop)).sub
      ((planarPathCoordinate_continuous i).comp (by fun_prop))).measurable
  have he:=lintegral_fourth_add_bound (P : Measure C(Icc (0:ℝ) T,ℝ×ℝ)) _
    (fun f=>-planarPathCoefficientIntegral (d.drift i) T hT t f) hx hc.measurable.neg
    C ((T*K)^4) hC (by positivity) hm ?_
  · simpa only [pathCompensated,sub_eq_add_neg] using he
  · apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((T*K)^4)) _).trans_eq (by simp)
    intro f
    apply ENNReal.ofReal_le_ofReal
    have hb':= (planarPathCoefficientIntegral_bound _ K (hb.mono (fun s hs=>hs i))
      T hT t t.2.1 f).trans (mul_le_mul_of_nonneg_right t.2.2 hK)
    rw [Real.norm_eq_abs] at hb'
    have he':=pow_le_pow_left₀ (abs_nonneg _) hb' 4
    simpa only [neg_pow,Even.neg_pow (by decide : Even (4:ℕ)),←abs_pow,
      abs_of_nonneg (show 0≤(planarPathCoefficientIntegral (d.drift i) T hT t f)^4 by positivity)] using he'

end PlanarCoefficientField
end
end LSV
