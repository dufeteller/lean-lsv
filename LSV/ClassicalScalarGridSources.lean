import LSV.ClassicalScalarGridDerivatives

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarCurve

def endpointScore (g : ClassicalPeriodicScalarCurve) (N : ℕ) (i : Fin N) (x : ℝ) : ℝ :=
  g.density.jet 1 (g.time N i.succ,x)/(g.density.jet 0) (g.time N i.succ,x)

def priceSourceField (g : ClassicalPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) (i : Fin N) (x : ℝ) : ℝ :=
  ((deriv (g.averagedCoeff N hN i).a x)+(g.averagedCoeff N hN i).a x+
    (g.averagedCoeff N hN i).a x*g.endpointScore N i x)^2/(g.averagedCoeff N hN i).a x

/-- For ONE fixed smooth scalar curve, compactness gives a bound independent
of the time grid. Its constant may depend on the minimum of q and therefore
on the initial data and torus. This is NOT the book's uniform-in-n positive-time
score moment estimate. No bound on any joint Fourier density enters. -/
theorem endpoint_score_uniform_bound (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) (i : Fin N) x, |g.endpointScore N i x| ≤ C := by
  obtain ⟨c,_,hc,_,hqb⟩ := positive_periodic_cylinder_bounds g.input.T g.input.L g.input.hL
    (g.density.jet 0) (g.density.continuous 0) g.density.positive (g.density.periodic 0)
  obtain ⟨B,hB,hder⟩ := periodic_cylinder_abs_bound g.input.T g.input.L g.input.hL
    (g.density.jet 1) (g.density.continuous 1)
    (g.density.periodic 1)
  refine ⟨B/c,div_nonneg hB hc.le,?_⟩
  intro N hN i x
  have htime := g.time_mem N hN i.succ
  have hqp := g.density.positive _ htime x
  dsimp [endpointScore]
  rw [abs_div,abs_of_pos hqp]
  calc
    _ ≤ B/(g.density.jet 0) (g.time N i.succ,x) := div_le_div_of_nonneg_right (hder _ htime x) hqp.le
    _ ≤ B/c := div_le_div_of_nonneg_left hB hc (hqb _ htime x).1

/-- Uniform control of the actual coefficient/score source in the finite
entropy inequality, independent of the grid and its Fourier solution. -/
theorem price_source_field_uniform_bound (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) (i : Fin N) x, g.priceSourceField N hN i x ≤ C := by
  obtain ⟨c,_,hc,_,ha⟩ := g.grid_price_uniform_ellipticity
  obtain ⟨A0,A1,A2,hA0,hA1,_,hAb⟩ := g.grid_price_uniform_derivative_bounds
  obtain ⟨S,hS,hSb⟩ := g.endpoint_score_uniform_bound
  let B := A1+A0+A0*S
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B^2/c,div_nonneg (sq_nonneg _) hc.le,?_⟩
  intro N hN i x
  let a := (g.averagedCoeff N hN i).a
  have ha0 : |a x| ≤ A0 := (hAb N hN i x).1
  have ha1 : |deriv a x| ≤ A1 := (hAb N hN i x).2.1
  have hs : |g.endpointScore N i x| ≤ S := hSb N hN i x
  have hprod : |a x*g.endpointScore N i x| ≤ A0*S := by
    rw [abs_mul]
    exact mul_le_mul ha0 hs (abs_nonneg _) hA0
  have hsum : |deriv a x+a x+a x*g.endpointScore N i x| ≤ B := by
    calc
      _ ≤ |deriv a x+a x|+|a x*g.endpointScore N i x| := abs_add_le _ _
      _ ≤ |deriv a x|+|a x|+|a x*g.endpointScore N i x| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ B := by dsimp [B]; linarith
  have hsq : (deriv a x+a x+a x*g.endpointScore N i x)^2 ≤ B^2 := by
    have hm := mul_le_mul hsum hsum (abs_nonneg _) hB
    nlinarith [sq_abs (deriv a x+a x+a x*g.endpointScore N i x)]
  change (deriv a x+a x+a x*g.endpointScore N i x)^2/a x ≤ _
  calc
    _ ≤ B^2/a x := div_le_div_of_nonneg_right hsq ((g.averagedCoeff N hN i).pa x).le
    _ ≤ B^2/c := div_le_div_of_nonneg_left (sq_nonneg _) hc (ha N hN i x).1

/-- Transfer to the actual scalar field of ANY candidate with these
coefficients and this marginal, without any candidate-density bound. -/
theorem actual_candidate_price_source_bound (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N (hN : 0 < N) (i : Fin N) (e : TorusLSVData),
      e.a=(g.averagedCoeff N hN i).a →
      e.q=(fun x => (g.density.jet 0) (g.time N i.succ,x)) →
      ∀ x, (e.coeff x)^2/e.a x ≤ C := by
  obtain ⟨C,hC,hb⟩ := g.price_source_field_uniform_bound
  refine ⟨C,hC,?_⟩
  intro N hN i e hea heq x
  have hdq : deriv e.q=(fun x => g.density.jet 1 (g.time N i.succ,x)) := by
    rw [heq]
    exact funext (fun x => (g.density.spatial 0 _ x).deriv)
  have hscore : e.S x=g.endpointScore N i x := by
    dsimp [TorusLSVData.S,endpointScore]
    rw [hdq,heq]
  have he : (e.coeff x)^2/e.a x=g.priceSourceField N hN i x := by
    dsimp [TorusLSVData.coeff,priceSourceField]
    rw [hea,hscore]
  rw [he]
  exact hb N hN i x
end ClassicalPeriodicScalarCurve
end
end LSV
