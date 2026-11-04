import LSV.FiniteGridFisherEnergy

open MeasureTheory Set
open scoped ContDiff BigOperators
namespace LSV
noncomputable section

theorem rectIntegral_eq_product_integral (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    rectIntegral Lx Ly (fun x y => F (x,y))=
      ∫ z, F z ∂((volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))) := by
  have hi := continuous_rect_integrable Lx Ly (fun x y => F (x,y)) hF
  exact (integral_prod F hi).symm

/-- Cauchy--Schwarz with actual rectangular Lebesgue integrals. -/
theorem rectangle_weighted_cauchy_schwarz (Lx Ly : ℝ) (p f g : ℝ × ℝ → ℝ)
    (hp : Continuous p) (hf : Continuous f) (hg : Continuous g) (hp0 : ∀ z, 0 ≤ p z) :
    (rectIntegral Lx Ly (fun x y => p (x,y)*f (x,y)*g (x,y)))^2 ≤
      (rectIntegral Lx Ly (fun x y => p (x,y)*(f (x,y))^2))*
      (rectIntegral Lx Ly (fun x y => p (x,y)*(g (x,y))^2)) := by
  let μ := (volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))
  have h1 : Continuous (fun z => p z*(f z)^2) := hp.mul (hf.pow 2)
  have h2 : Continuous (fun z => p z*f z*g z) := (hp.mul hf).mul hg
  have h3 : Continuous (fun z => p z*(g z)^2) := hp.mul (hg.pow 2)
  have hh := weighted_cauchy_schwarz (μ := μ) p f g (ae_of_all _ hp0)
    (continuous_rect_integrable Lx Ly (fun x y => p (x,y)*(f (x,y))^2) h1)
    (continuous_rect_integrable Lx Ly (fun x y => p (x,y)*f (x,y)*g (x,y)) h2)
    (continuous_rect_integrable Lx Ly (fun x y => p (x,y)*(g (x,y))^2) h3)
  dsimp only [μ] at hh
  rw [← rectIntegral_eq_product_integral Lx Ly (fun z => p z*f z*g z) h2,
    ← rectIntegral_eq_product_integral Lx Ly (fun z => p z*(f z)^2) h1,
    ← rectIntegral_eq_product_integral Lx Ly (fun z => p z*(g z)^2) h3] at hh
  exact hh

/-- Spatial L1 derivative norms from Fisher energy. No lower bound for p
is used; strict positivity belongs only to each smooth finite candidate. -/
theorem rectangle_l1_fisher_bound (Lx Ly : ℝ) (p R : ℝ × ℝ → ℝ)
    (hp : Continuous p) (hR : Continuous R) (hpos : ∀ z, 0 < p z) :
    (rectIntegral Lx Ly (fun x y => |R (x,y)|))^2 ≤
      (rectIntegral Lx Ly (fun x y => p (x,y)))*
      (rectIntegral Lx Ly (fun x y => (R (x,y))^2/p (x,y))) := by
  have hratio : Continuous (fun z => |R z|/p z) :=
    hR.abs.div hp (fun z => ne_of_gt (hpos z))
  have hh := rectangle_weighted_cauchy_schwarz Lx Ly p (fun z => |R z|/p z) (fun _ => 1)
    hp hratio continuous_const (fun z => (hpos z).le)
  have h1 : (fun x y => p (x,y)*(|R (x,y)|/p (x,y))*1)=(fun x y => |R (x,y)|) := by
    funext x y
    field_simp [ne_of_gt (hpos (x,y))]
  have h2 : (fun x y => p (x,y)*(|R (x,y)|/p (x,y))^2)=(fun x y => (R (x,y))^2/p (x,y)) := by
    funext x y
    field_simp [ne_of_gt (hpos (x,y))]
    rw [sq_abs]
  have h3 : (fun x y => p (x,y)*(1:ℝ)^2)=(fun x y => p (x,y)) := by simp
  rw [h1,h2,h3] at hh
  simpa only [mul_comm] using hh

namespace TorusLSVData

def priceGradientL1 (d : TorusLSVData) : ℝ := rectIntegral d.Lx d.Ly (fun x y => |partialX d.p (x,y)|)
def factorGradientL1 (d : TorusLSVData) : ℝ := rectIntegral d.Lx d.Ly (fun x y => |partialY d.p (x,y)|)
def gradientL1 (d : TorusLSVData) : ℝ := d.priceGradientL1+d.factorGradientL1

theorem priceGradientL1_fisher (d : TorusLSVData) :
    d.priceGradientL1^2 ≤ (rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))*d.priceFisher :=
  rectangle_l1_fisher_bound d.Lx d.Ly d.p (partialX d.p) d.sp.continuous (smooth_partialX _ d.sp).continuous d.pp

theorem factorGradientL1_fisher (d : TorusLSVData) :
    d.factorGradientL1^2 ≤ (rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))*d.factorFisher :=
  rectangle_l1_fisher_bound d.Lx d.Ly d.p (partialY d.p) d.sp.continuous (smooth_partialY _ d.sp).continuous d.pp

theorem gradientL1_fisher (d : TorusLSVData) :
    d.gradientL1^2 ≤ 2*(rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)))*(d.priceFisher+d.factorFisher) := by
  have hx := d.priceGradientL1_fisher
  have hy := d.factorGradientL1_fisher
  dsimp [gradientL1]
  nlinarith [sq_nonneg (d.priceGradientL1-d.factorGradientL1)]
end TorusLSVData

namespace PeriodicScalarGrid.FiniteFourierTrajectory
variable {N : ℕ} {g : PeriodicScalarGrid N} {m : ℕ} {κ : ℝ}

/-- L2-in-time control of the spatial W1,1 seminorm of the very same
trajectory. Mass one is derived from the stored exact marginal constraints. -/
theorem gradient_sum_bound (s : g.FiniteFourierTrajectory m κ) (hτ : 0 ≤ g.tau)
    (B : ℝ) (hF : (∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) ≤ B) :
    (∑ i : Fin N, g.tau*(s.D i.succ).gradientL1^2) ≤ 2*B := by
  have hm (k : Fin (N+1)) : rectIntegral (s.D k).Lx (s.D k).Ly (fun x y => (s.D k).p (x,y))=1 := by
    rw [(s.profile k).1,(s.profile k).2.1]
    exact s.mass k
  calc
    _ ≤ ∑ i : Fin N, 2*(g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) :=
      Finset.sum_le_sum (fun i _ => by
        have hh := (s.D i.succ).gradientL1_fisher
        rw [hm i.succ] at hh
        convert mul_le_mul_of_nonneg_left hh hτ using 1 <;> ring)
    _ = 2*(∑ i : Fin N, g.tau*((s.D i.succ).priceFisher+(s.D i.succ).factorFisher)) := by rw [Finset.mul_sum]
    _ ≤ 2*B := mul_le_mul_of_nonneg_left hF (by norm_num)
end PeriodicScalarGrid.FiniteFourierTrajectory
end
end LSV
