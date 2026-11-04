import LSV.FiveTermDual
import LSV.PeriodicTemporalMultiplication

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Packaging of five INTEGRABLE coefficients, used internally after their
integrability has been derived from the solved LSV approximations. -/
structure PeriodicDissipationDualData (T Lx Ly : ℝ) where
  p : ℝ × (ℝ × ℝ) → ℝ
  F : ℝ × (ℝ × ℝ) → ℝ
  B : ℝ × (ℝ × ℝ) → ℝ
  cx : ℝ × (ℝ × ℝ) → ℝ
  cy : ℝ × (ℝ × ℝ) → ℝ
  ip : Integrable p (activeRectMeasure T Lx Ly)
  iF : Integrable F (activeRectMeasure T Lx Ly)
  iB : Integrable B (activeRectMeasure T Lx Ly)
  icx : Integrable cx (activeRectMeasure T Lx Ly)
  icy : Integrable cy (activeRectMeasure T Lx Ly)

namespace PeriodicDissipationDualData
variable {T Lx Ly : ℝ} (d : PeriodicDissipationDualData T Lx Ly)

def term (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) : Fin 5 → ℝ × (ℝ × ℝ) → ℝ
  | 0 => fun w => d.F w*periodicTimeTestDerivative Lx Ly (1,0) Ψ.1 w
  | 1 => fun w => d.B w*Ψ.1 w
  | 2 => fun w => d.cx w*(Ψ.1 w)^2
  | 3 => fun w => d.p w*periodicTimeTestDerivative Lx Ly (0,1) Ψ.2 w
  | 4 => fun w => d.cy w*(Ψ.2 w)^2

theorem term_integrable (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) (i : Fin 5) :
    Integrable (d.term Ψ i) (activeRectMeasure T Lx Ly) := by
  fin_cases i
  · exact periodicTimeTest_product_integrable _ _ _ _ d.iF _ (periodicTimeTest_derivative_continuous Ψ.1 (1,0))
  · exact periodicTimeTest_product_integrable _ _ _ _ d.iB _ Ψ.1.property.1.continuous
  · exact periodicTimeTest_product_integrable _ _ _ _ d.icx _ (Ψ.1.property.1.continuous.pow 2)
  · exact periodicTimeTest_product_integrable _ _ _ _ d.ip _ (periodicTimeTest_derivative_continuous Ψ.2 (0,1))
  · exact periodicTimeTest_product_integrable _ _ _ _ d.icy _ (Ψ.2.property.1.continuous.pow 2)

def density (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) : ℝ × (ℝ × ℝ) → ℝ :=
  fiveDualDensity (d.term Ψ 0) (d.term Ψ 1) (d.term Ψ 2) (d.term Ψ 3) (d.term Ψ 4)

def weightedDual (φ : scalarCompactTests) (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) : ℝ :=
  ∫ w, φ w.1*d.density Ψ w ∂activeRectMeasure T Lx Ly

theorem density_integrable (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) :
    Integrable (d.density Ψ) (activeRectMeasure T Lx Ly) :=
  fiveDualDensity_integrable _ _ _ _ _ (d.term_integrable Ψ 0) (d.term_integrable Ψ 1)
    (d.term_integrable Ψ 2) (d.term_integrable Ψ 3) (d.term_integrable Ψ 4)

theorem weighted_term_integrable (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) (i : Fin 5) :
    Integrable (fun w => φ w.1*d.term Ψ i w) (activeRectMeasure T Lx Ly) := by
  have hh := periodicTimeTest_product_integrable _ _ _ _ (d.term_integrable Ψ i)
    (fun w => φ w.1) (φ.property.1.continuous.comp continuous_fst)
  simpa only [mul_comm] using hh

theorem weighted_density_integrable (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) :
    Integrable (fun w => φ w.1*d.density Ψ w) (activeRectMeasure T Lx Ly) := by
  have hh := periodicTimeTest_product_integrable _ _ _ _ (d.density_integrable Ψ)
    (fun w => φ w.1) (φ.property.1.continuous.comp continuous_fst)
  simpa only [mul_comm] using hh

theorem weightedDual_split (φ : scalarCompactTests)
    (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) :
    d.weightedDual φ Ψ=
      (-2*(∫ w, φ w.1*d.term Ψ 0 w ∂activeRectMeasure T Lx Ly)-
        2*(∫ w, φ w.1*d.term Ψ 1 w ∂activeRectMeasure T Lx Ly)-
        (∫ w, φ w.1*d.term Ψ 2 w ∂activeRectMeasure T Lx Ly))+
      (-2*(∫ w, φ w.1*d.term Ψ 3 w ∂activeRectMeasure T Lx Ly)-
        (∫ w, φ w.1*d.term Ψ 4 w ∂activeRectMeasure T Lx Ly)) :=
  weighted_fiveDualDensity_integral _ _ _ _ _ _ (d.weighted_term_integrable φ Ψ 0)
    (d.weighted_term_integrable φ Ψ 1) (d.weighted_term_integrable φ Ψ 2)
    (d.weighted_term_integrable φ Ψ 3) (d.weighted_term_integrable φ Ψ 4)

/-- All five actual coefficient limits suffice for weighted dual convergence.
Time-test bounds and mixed integrabilities are derived internally. -/
theorem weightedDual_tendsto (dn : ℕ → PeriodicDissipationDualData T Lx Ly)
    (hp : Tendsto (fun n => ∫ w, |(dn n).p w-d.p w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
    (hF : Tendsto (fun n => ∫ w, |(dn n).F w-d.F w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
    (hB : Tendsto (fun n => ∫ w, |(dn n).B w-d.B w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
    (hcx : Tendsto (fun n => ∫ w, |(dn n).cx w-d.cx w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
    (hcy : Tendsto (fun n => ∫ w, |(dn n).cy w-d.cy w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
    (φ : scalarCompactTests) (Ψ : periodicSpaceTimeTests Lx Ly × periodicSpaceTimeTests Lx Ly) :
    Tendsto (fun n => (dn n).weightedDual φ Ψ) atTop (𝓝 (d.weightedDual φ Ψ)) := by
  have ht {fn : ℕ → ℝ × (ℝ × ℝ) → ℝ} {f : ℝ × (ℝ × ℝ) → ℝ}
      (hfn : ∀ n, Integrable (fn n) (activeRectMeasure T Lx Ly))
      (hf : Integrable f (activeRectMeasure T Lx Ly))
      (hl : Tendsto (fun n => ∫ w, |fn n w-f w| ∂activeRectMeasure T Lx Ly) atTop (𝓝 0))
      (k : ℝ × (ℝ × ℝ) → ℝ) (hk : Continuous k) :
      Tendsto (fun n => ∫ w, φ w.1*(fn n w*k w) ∂activeRectMeasure T Lx Ly)
        atTop (𝓝 (∫ w, φ w.1*(f w*k w) ∂activeRectMeasure T Lx Ly)) := by
    have hcont : Continuous (fun w => φ w.1*k w) := (φ.property.1.continuous.comp continuous_fst).mul hk
    obtain ⟨C,hC,hb⟩ := continuous_active_rect_bound T Lx Ly _ hcont
    have hh := l1_test_integral_tendsto fn f (fun w => φ w.1*k w) C hfn hf hcont.aestronglyMeasurable hC hb hl
    have he (a : ℝ × (ℝ × ℝ) → ℝ) : (fun w => φ w.1*(a w*k w))=(fun w => a w*(φ w.1*k w)) := by funext w; ring
    simpa only [he] using hh
  have h0 := ht (fun n => (dn n).iF) d.iF hF _ (periodicTimeTest_derivative_continuous Ψ.1 (1,0))
  have h1 := ht (fun n => (dn n).iB) d.iB hB _ Ψ.1.property.1.continuous
  have h2 := ht (fun n => (dn n).icx) d.icx hcx (fun w => (Ψ.1 w)^2) (Ψ.1.property.1.continuous.pow 2)
  have h3 := ht (fun n => (dn n).ip) d.ip hp _ (periodicTimeTest_derivative_continuous Ψ.2 (0,1))
  have h4 := ht (fun n => (dn n).icy) d.icy hcy (fun w => (Ψ.2 w)^2) (Ψ.2.property.1.continuous.pow 2)
  simp_rw [weightedDual_split]
  exact (((h0.const_mul (-2)).sub (h1.const_mul 2)).sub h2).add ((h3.const_mul (-2)).sub h4)
end PeriodicDissipationDualData
end
end LSV
