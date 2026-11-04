import LSV.ExponentialParametrization

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Primitive periodic COEFFICIENTS only. There is no joint density,
solution, entropy bound or flux formula in these construction data. -/
structure PeriodicLSVCoefficients where
  Lx : ℝ
  Ly : ℝ
  hLx : 0 < Lx
  hLy : 0 < Ly
  V : ℝ × ℝ → ℝ
  rho : ℝ × ℝ → ℝ
  a : ℝ → ℝ
  eta : ℝ → ℝ
  b : ℝ → ℝ
  sV : ContDiff ℝ ∞ V
  srho : ContDiff ℝ ∞ rho
  sa : ContDiff ℝ ∞ a
  seta : ContDiff ℝ ∞ eta
  sb : ContDiff ℝ ∞ b
  pV : ∀ w, 0 < V w
  pa : ∀ x, 0 < a x
  peta : ∀ y, 0 < eta y
  per_V : PeriodicXY V Lx Ly
  per_rho : PeriodicXY rho Lx Ly
  per_a : Function.Periodic a Lx
  per_eta : Function.Periodic eta Ly
  per_b : Function.Periodic b Ly

namespace PeriodicLSVCoefficients

def densityData (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly) : TorusLSVData where
  Lx := d.Lx
  Ly := d.Ly
  hLx := d.hLx
  hLy := d.hLy
  p := expDensity d.Ly q z
  V := d.V
  rho := d.rho
  a := d.a
  eta := d.eta
  b := d.b
  sp := expDensity_smooth d.Ly d.hLy q z hq hz
  sV := d.sV
  srho := d.srho
  sa := d.sa
  seta := d.seta
  sb := d.sb
  pp := expDensity_pos d.Ly d.hLy q z hpq hz.continuous
  pV := d.pV
  pa := d.pa
  peta := d.peta
  per_p := expDensity_periodic d.Lx d.Ly q z hpqper hzper
  per_V := d.per_V
  per_rho := d.per_rho
  per_a := d.per_a
  per_eta := d.per_eta
  per_b := d.per_b

theorem densityData_marginal (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly) :
    (d.densityData q z hq hpq hpqper hz hzper).q = q := by
  funext x
  exact expDensity_marginal d.Ly d.hLy q z hz.continuous x

theorem densityData_zeta (d : PeriodicLSVCoefficients) (q : ℝ → ℝ) (z : ℝ × ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q) (hpq : ∀ x, 0 < q x) (hpqper : Function.Periodic q d.Lx)
    (hz : ContDiff ℝ ∞ z) (hzper : PeriodicXY z d.Lx d.Ly) (w : ℝ × ℝ) :
    (d.densityData q z hq hpq hpqper hz hzper).zeta w =
      z w-Real.log (expPartition d.Ly z w.1) := by
  unfold TorusLSVData.zeta
  rw [d.densityData_marginal q z hq hpq hpqper hz hzper]
  exact expDensity_log_ratio d.Ly d.hLy q z hpq hz.continuous w
end PeriodicLSVCoefficients

variable {ι : Type*} [Fintype ι]

def finiteEntropyPotential (B : ι → ℝ × ℝ → ℝ) (c : ι → ℝ) (w : ℝ × ℝ) : ℝ :=
  ∑ i, c i*B i w

theorem finiteEntropyPotential_smooth (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (c : ι → ℝ) :
    ContDiff ℝ ∞ (finiteEntropyPotential B c) := by
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (hB i)

theorem finiteEntropyPotential_periodic (Lx Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, PeriodicXY (B i) Lx Ly) (c : ι → ℝ) :
    PeriodicXY (finiteEntropyPotential B c) Lx Ly := by
  constructor
  · intro y x
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => c i*t) ((hB i).1 y x)
  · intro x y
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun t : ℝ => c i*t) ((hB i).2 x y)

theorem finiteEntropyPotential_continuous (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, Continuous (B i)) :
    Continuous (fun w : (ι → ℝ) × (ℝ × ℝ) => finiteEntropyPotential B w.1 w.2) := by
  apply continuous_finsetSum
  intro i _
  exact ((continuous_apply i).comp continuous_fst).mul ((hB i).comp continuous_snd)

/-- The zero-y-mean condition defining the book's finite space is preserved
by the actual finite combination, rather than added to the density. -/
theorem finiteEntropyPotential_mean_zero (Ly : ℝ) (B : ι → ℝ × ℝ → ℝ)
    (hB : ∀ i, Continuous (B i))
    (hmean : ∀ i x, marginal Ly (B i) x=0) (c : ι → ℝ) (x : ℝ) :
    marginal Ly (finiteEntropyPotential B c) x=0 := by
  unfold marginal finiteEntropyPotential
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_const_mul]
    change c i*marginal Ly (B i) x=0
    rw [hmean i x,mul_zero]
  · intro i _
    exact (((hB i).comp (continuous_const.prodMk continuous_id)).const_mul (c i)).integrableOn_Icc
end
end LSV
