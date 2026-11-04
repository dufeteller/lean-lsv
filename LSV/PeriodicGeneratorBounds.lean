import LSV.FiniteTrajectoryWeakTime

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

theorem abs_rectIntegral_le (Lx Ly : ℝ) (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    |rectIntegral Lx Ly (fun x y => F (x,y))| ≤ rectIntegral Lx Ly (fun x y => |F (x,y)|) := by
  rw [rectIntegral_eq_product_integral Lx Ly F hF,rectIntegral_eq_product_integral Lx Ly _ hF.abs]
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := (volume.restrict (Icc 0 Lx)).prod (volume.restrict (Icc 0 Ly))) F

/-- Pointwise generator estimate needs no derivative of the density or of
its conditional moment. Calibration will control the remaining aw*p flux. -/
theorem generator_flux_algebra_bound (M etaMax bMax p aw rho eta b u v w z : ℝ)
    (hM : 0 ≤ M) (hEtaMax : 0 ≤ etaMax) (hBMax : 0 ≤ bMax)
    (hp : 0 ≤ p) (haw : 0 ≤ aw) (heta : 0 ≤ eta) (hetaMax : eta ≤ etaMax)
    (hrho : |rho| ≤ 1) (hb : |b| ≤ bMax)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hw : |w| ≤ M/2) (hz : |z| ≤ M) :
    |u*(aw*p)+v*(rho*eta*Real.sqrt aw*p)+w*(eta^2*p)+z*(b*p)| ≤
      M*((1+etaMax/2)*(aw*p)+(etaMax/2+etaMax^2/2+bMax)*p) := by
  have hsq : Real.sqrt aw ≤ (aw+1)/2 := by
    nlinarith [Real.sq_sqrt haw,sq_nonneg (Real.sqrt aw-1)]
  have hReta : |rho| *eta ≤ etaMax := by
    have hh := mul_le_mul hrho hetaMax heta zero_le_one
    simpa only [one_mul] using hh
  have hC : |rho*eta*Real.sqrt aw*p| ≤ etaMax*(aw*p+p)/2 := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg heta,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg hp]
    have hh := mul_le_mul hReta hsq (Real.sqrt_nonneg _) hEtaMax
    have hm := mul_le_mul_of_nonneg_right hh hp
    convert hm using 1 <;> ring
  have hE2 : eta^2 ≤ etaMax^2 := by nlinarith
  have h1 : |u*(aw*p)| ≤ M*(aw*p) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg haw hp)]
    exact mul_le_mul_of_nonneg_right hu (mul_nonneg haw hp)
  have h2 : |v*(rho*eta*Real.sqrt aw*p)| ≤ M*(etaMax*(aw*p+p)/2) := by
    rw [abs_mul]
    exact mul_le_mul hv hC (abs_nonneg _) hM
  have h3 : |w*(eta^2*p)| ≤ (M/2)*(etaMax^2*p) := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
    exact mul_le_mul hw (mul_le_mul_of_nonneg_right hE2 hp) (mul_nonneg (sq_nonneg _) hp) (by positivity)
  have h4 : |z*(b*p)| ≤ M*(bMax*p) := by
    rw [abs_mul,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul hz (mul_le_mul_of_nonneg_right hb hp) (mul_nonneg (abs_nonneg _) hp) hM
  calc
    _ ≤ |u*(aw*p)+v*(rho*eta*Real.sqrt aw*p)+w*(eta^2*p)|+|z*(b*p)| := abs_add_le _ _
    _ ≤ (|u*(aw*p)+v*(rho*eta*Real.sqrt aw*p)|+|w*(eta^2*p)|)+|z*(b*p)| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ ((|u*(aw*p)|+|v*(rho*eta*Real.sqrt aw*p)|)+|w*(eta^2*p)|)+|z*(b*p)| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ ((M*(aw*p)+M*(etaMax*(aw*p+p)/2))+(M/2)*(etaMax^2*p))+M*(bMax*p) :=
      add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

namespace TorusLSVData

theorem calibrated_price_flux_mass_bound (d : TorusLSVData) (aMax : ℝ)
    (ha : ∀ x ∈ Icc 0 d.Lx, d.a x ≤ aMax) :
    rectIntegral d.Lx d.Ly (fun x y => d.P (x,y)) ≤
      aMax*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := by
  have hs (x : ℝ) : (∫ y in Icc 0 d.Ly, d.P (x,y))=d.a x*d.q x := by
    have he : (fun y => d.P (x,y))=(fun y => d.a x*(d.w (x,y)*d.p (x,y))) := by
      funext y
      dsimp [P,aw]
      ring
    rw [he,integral_const_mul,d.calibration_mass]
  have hl : Integrable (fun x => ∫ y in Icc 0 d.Ly, d.P (x,y)) (volume.restrict (Icc 0 d.Lx)) :=
    (smooth_marginal d.Ly d.P d.smooth_P).continuous.integrableOn_Icc
  have hr : Integrable (fun x => aMax*d.q x) (volume.restrict (Icc 0 d.Lx)) :=
    (d.smooth_q.continuous.const_mul aMax).integrableOn_Icc
  have hh := integral_mono_ae hl hr ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => by
    change (∫ y in Icc 0 d.Ly, d.P (x,y)) ≤ aMax*d.q x
    rw [hs]
    exact mul_le_mul_of_nonneg_right (ha x hx) (d.q_pos x).le))
  rw [integral_const_mul] at hh
  exact hh

def weakTestKernel (d : TorusLSVData) (φ : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : ℝ :=
  (partialX (partialX φ) w-partialX φ w)/2*d.P w+
    partialY (partialX φ) w*d.C0 w+partialY (partialY φ) w/2*d.H w+partialY φ w*d.J w

theorem smooth_weakTestKernel (d : TorusLSVData) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (d.weakTestKernel φ) := by
  exact (((((smooth_partialX _ (smooth_partialX _ hφ)).sub (smooth_partialX _ hφ)).div_const 2).mul d.smooth_P).add
    ((smooth_partialY _ (smooth_partialX _ hφ)).mul d.smooth_C0)).add
    (((smooth_partialY _ (smooth_partialY _ hφ)).div_const 2).mul d.smooth_H) |>.add
    ((smooth_partialY _ hφ).mul d.smooth_J)

/-- Derivative bounds for a test on the actual fundamental rectangle. -/
def TestDerivativeBound (d : TorusLSVData) (φ : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ w ∈ fundamentalRectangle d.Lx d.Ly,
    |partialX φ w| ≤ M ∧ |partialX (partialX φ) w| ≤ M ∧
    |partialY (partialX φ) w| ≤ M ∧ |partialY (partialY φ) w| ≤ M ∧ |partialY φ w| ≤ M

/-- Weak generator norm bound from actual calibration and primitive
coefficient envelopes. It is independent of the candidate density. -/
theorem operator_test_uniform_bound (d : TorusLSVData) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hpφ : PeriodicXY φ d.Lx d.Ly)
    (M aMax etaMax bMax : ℝ) (hM : 0 ≤ M) (hEta : 0 ≤ etaMax) (hB : 0 ≤ bMax)
    (ha : ∀ x ∈ Icc 0 d.Lx, d.a x ≤ aMax)
    (heta : ∀ y ∈ Icc 0 d.Ly, d.eta y ≤ etaMax)
    (hb : ∀ y ∈ Icc 0 d.Ly, |d.b y| ≤ bMax)
    (hrho : ∀ w ∈ fundamentalRectangle d.Lx d.Ly, |d.rho w| ≤ 1)
    (hTest : d.TestDerivativeBound φ M) :
    |rectIntegral d.Lx d.Ly (fun x y => φ (x,y)*d.operator (x,y))| ≤
      M*((1+etaMax/2)*aMax+etaMax/2+etaMax^2/2+bMax)*
        rectIntegral d.Lx d.Ly (fun x y => d.p (x,y)) := by
  rw [d.operator_test_pairing φ hφ hpφ]
  change |rectIntegral d.Lx d.Ly (fun x y => d.weakTestKernel φ (x,y))| ≤ _
  have hpoint : ∀ z ∈ fundamentalRectangle d.Lx d.Ly, |d.weakTestKernel φ z| ≤
      M*((1+etaMax/2)*d.P z+(etaMax/2+etaMax^2/2+bMax)*d.p z) := by
    intro z hz
    obtain ⟨hx,hxx,hyx,hyy,hy⟩ := hTest z hz
    have hprice : |(partialX (partialX φ) z-partialX φ z)/2| ≤ M := by
      rw [abs_div]
      rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh : |partialX (partialX φ) z-partialX φ z| ≤ 2*M := by
        have hh := abs_sub_le (partialX (partialX φ) z) 0 (partialX φ z)
        simp only [sub_zero,zero_sub,abs_neg] at hh
        linarith
      linarith
    have hyy2 : |partialY (partialY φ) z/2| ≤ M/2 := by
      rw [abs_div]
      rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    exact generator_flux_algebra_bound M etaMax bMax (d.p z) (d.aw z) (d.rho z) (d.eta z.2) (d.b z.2)
      _ _ _ _ hM hEta hB (d.pp z).le (d.aw_pos z).le (d.peta z.2).le (heta z.2 hz.2)
      (hrho z hz) (hb z.2 hz.2) hprice hyx hyy2 hy
  have hG1 : Continuous (fun z => (1+etaMax/2)*d.P z) := d.smooth_P.continuous.const_mul _
  have hG2 : Continuous (fun z => (etaMax/2+etaMax^2/2+bMax)*d.p z) := d.sp.continuous.const_mul _
  have hbound := rectIntegral_mono_on d.Lx d.Ly _ _ (d.smooth_weakTestKernel φ hφ).continuous.abs
    ((hG1.add hG2).const_mul M) hpoint
  have hn := abs_rectIntegral_le d.Lx d.Ly _ (d.smooth_weakTestKernel φ hφ).continuous
  have hi : rectIntegral d.Lx d.Ly (fun x y => M*((1+etaMax/2)*d.P (x,y)+
      (etaMax/2+etaMax^2/2+bMax)*d.p (x,y))) =
      M*((1+etaMax/2)*rectIntegral d.Lx d.Ly (fun x y => d.P (x,y))+
      (etaMax/2+etaMax^2/2+bMax)*rectIntegral d.Lx d.Ly (fun x y => d.p (x,y))) := by
    rw [rectIntegral_const_mul,rectIntegral_add d.Lx d.Ly
      (fun x y => (1+etaMax/2)*d.P (x,y)) (fun x y => (etaMax/2+etaMax^2/2+bMax)*d.p (x,y)) hG1 hG2,
      rectIntegral_const_mul,rectIntegral_const_mul]
  change rectIntegral d.Lx d.Ly (fun x y => |d.weakTestKernel φ (x,y)|) ≤
    rectIntegral d.Lx d.Ly (fun x y => M*((1+etaMax/2)*d.P (x,y)+
      (etaMax/2+etaMax^2/2+bMax)*d.p (x,y))) at hbound
  rw [hi] at hbound
  have hflux := d.calibrated_price_flux_mass_bound aMax ha
  have hm := mul_le_mul_of_nonneg_left hflux (mul_nonneg hM (by positivity : 0 ≤ 1+etaMax/2))
  have hfinal := hn.trans hbound
  nlinarith
end TorusLSVData
end
end LSV
