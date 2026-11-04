import LSV.ScalarScoreTimeDerivative
import LSV.ScalarCurveGrid

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarCurve

def scoreMoment (g : SmoothPeriodicScalarCurve) (n : ℕ) : ℝ → ℝ :=
  scalarEvenScoreMoment g.q g.initial.Lx n

theorem scoreMoment_nonnegative (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (t : ℝ) (ht : t∈Icc 0 g.T) : 0≤g.scoreMoment n t := by
  apply integral_nonneg
  intro x
  apply mul_nonneg (g.positive_q t ht x).le
  rw [show 2*n+2=2*(n+1) by omega,pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem scoreMoment_hasDerivAt (g : SmoothPeriodicScalarCurve) (n : ℕ)
    (t : ℝ) (ht : t∈Ioo 0 g.T) :
    HasDerivAt (g.scoreMoment n)
      (∫ x in Icc 0 g.initial.Lx,
        scalarScoreSpatialRate (fun y => g.q (t,y))
          (scalarScoreVelocity (fun y => g.a (t,y)) (fun y => g.q (t,y))) n x) t := by
  have ha : ContDiff ℝ ∞ (fun x => g.a (t,x)) := g.smooth_a.comp (contDiff_const.prodMk contDiff_id)
  have hq : ContDiff ℝ ∞ (fun x => g.q (t,x)) := g.smooth_q.comp (contDiff_const.prodMk contDiff_id)
  have hp := g.positive_q t ⟨ht.1.le,ht.2.le⟩
  apply scalarEvenScoreMoment_hasDerivAt g.q g.smooth_q g.initial.Lx g.T t ht g.positive_q
    _ (scalarScoreVelocity_smooth _ _ ha hq hp)
  intro x
  rw [g.scalar_pde t ⟨ht.1.le,ht.2.le⟩ x]
  rw [← scalarForward_from_flux _ _ _ (g.smooth_a.mul g.smooth_q) t rfl x,
    scalarScoreVelocity_forward _ _ ha hq hp]

/-- The scalar PDE gives the actual differential inequality, rather than
just an estimate for a spatial expression. Its constants do not depend on
the period, a positive minimum of q, or its initial score. -/
theorem scoreMoment_riccati (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (t : ℝ) (ht : t∈Ioo 0 g.T) :
    deriv (g.scoreMoment 0) t≤-(amin/2)*(g.scoreMoment 0 t)^2+
      (K^2/amin)*(1+g.scoreMoment 0 t) := by
  rw [(g.scoreMoment_hasDerivAt 0 t ht).deriv]
  have he := scalarScore_spatial_riccati (fun x => g.a (t,x)) (fun x => g.q (t,x))
    g.initial.Lx amin K g.initial.hLx.le hm hK
    (g.smooth_a.comp (contDiff_const.prodMk contDiff_id))
    (g.smooth_q.comp (contDiff_const.prodMk contDiff_id))
    (g.positive_q t ⟨ht.1.le,ht.2.le⟩) (g.periodic_a t) (g.periodic_q t)
    (ha t ⟨ht.1.le,ht.2.le⟩) (hder t ⟨ht.1.le,ht.2.le⟩) (g.mass_q t ⟨ht.1.le,ht.2.le⟩)
  simpa only [scoreMoment,scalarEvenScoreMoment,scalarTimeScore_slice g.q g.smooth_q,
    mul_zero,zero_add] using he

theorem scoreMoment_even_energy (g : SmoothPeriodicScalarCurve) (amin K : ℝ)
    (hm : 0<amin) (hK : 0≤K)
    (ha : ∀ t∈Icc 0 g.T, ∀ x, amin≤g.a (t,x))
    (hder : ∀ t∈Icc 0 g.T, ∀ x,
      |deriv (fun y => g.a (t,y)) x|+|deriv (deriv (fun y => g.a (t,y))) x|≤K)
    (n : ℕ) (t : ℝ) (ht : t∈Ioo 0 g.T) :
    let P : ℝ := (2*(n:ℝ)+2)*(2*(n:ℝ)+1)
    deriv (g.scoreMoment n) t≤
      -(P*amin/4)*(∫ x in Icc 0 g.initial.Lx,
        g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*n)*
          (deriv (scalarScore (fun y => g.q (t,y))) x)^2)+
      (P*K^2/(2*amin))*((∫ x in Icc 0 g.initial.Lx,
        g.q (t,x)*(scalarScore (fun y => g.q (t,y)) x)^(2*n))+g.scoreMoment n t) := by
  rw [(g.scoreMoment_hasDerivAt n t ht).deriv]
  simpa only [scoreMoment,scalarEvenScoreMoment,scalarTimeScore_slice g.q g.smooth_q] using
    scalarScore_spatial_even_energy (fun x => g.a (t,x)) (fun x => g.q (t,x))
      g.initial.Lx amin K g.initial.hLx.le hm hK
      (g.smooth_a.comp (contDiff_const.prodMk contDiff_id))
      (g.smooth_q.comp (contDiff_const.prodMk contDiff_id))
      (g.positive_q t ⟨ht.1.le,ht.2.le⟩) (g.periodic_a t) (g.periodic_q t)
      (ha t ⟨ht.1.le,ht.2.le⟩) (hder t ⟨ht.1.le,ht.2.le⟩) n

end SmoothPeriodicScalarCurve
end
end LSV
