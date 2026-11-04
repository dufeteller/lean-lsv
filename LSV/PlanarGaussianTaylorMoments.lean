import LSV.PlanarEulerIncrementMGF
import LSV.ScalarTaylorGeneratorError

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section

namespace PlanarGaussianStep

/-- Third moments of actual Gaussian increments are finite, with no moment
assumption on the current location or on an initial distribution. -/
theorem kernel_increment_projection_third_integrable (d : PlanarGaussianStep)
    (z v : ℝ × ℝ) :
    Integrable (fun y => |v.1*(y.1-z.1)+v.2*(y.2-z.2)|^3) (d.kernel z) := by
  have hi := (d.kernel_projection_exp_integrable z v 1).add
    (d.kernel_projection_exp_integrable z v (-1))
  refine Integrable.mono' (hi.const_mul 6) (by fun_prop) ?_
  exact ae_of_all _ (fun y => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ |v.1*(y.1-z.1)+v.2*(y.2-z.2)|^3), one_mul, neg_one_mul, Pi.add_apply]
      using third_abs_power_le_two_exp (v.1*(y.1-z.1)+v.2*(y.2-z.2)))

theorem kernel_increment_norm_third_integrable (d : PlanarGaussianStep) (z : ℝ × ℝ) :
    Integrable (fun y => ‖y-z‖^3) (d.kernel z) := by
  have hx : Integrable (fun y : ℝ × ℝ => |y.1-z.1|^3) (d.kernel z) := by
    simpa using d.kernel_increment_projection_third_integrable z (1,0)
  have hy : Integrable (fun y : ℝ × ℝ => |y.2-z.2|^3) (d.kernel z) := by
    simpa using d.kernel_increment_projection_third_integrable z (0,1)
  refine Integrable.mono' (hx.add hy) (by fun_prop) (ae_of_all _ (fun y => ?_))
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖y-z‖^3)]
  simp only [Pi.add_apply, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  rcases le_total |y.1-z.1| |y.2-z.2| with hh | hh
  · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left hh]; exact le_add_of_nonneg_right (by positivity)

end PlanarGaussianStep
namespace PlanarCoefficientField

/-- The true time-integrated planar Euler kernel has a uniform O(h^(3/2))
third moment for each coordinate. No temporal continuity is used. -/
theorem eulerStep_coordinate_third_lintegral (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z v : ℝ × ℝ) (hv : v=(1,0) ∨ v=(0,1)) :
    (∫⁻y,ENNReal.ofReal (|v.1*(y.1-z.1)+v.2*(y.2-z.2)|^3)
      ∂(d.eulerStep t h).kernel z) ≤
      ENNReal.ofReal (12*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h) := by
  let r := (Real.sqrt h)⁻¹
  let B := Real.exp (K*(Real.sqrt T+1/2))
  have hr : 0<r := inv_pos.mpr (Real.sqrt_pos.2 hh)
  have hr2 : r^2*h=1 := by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hh.le,inv_mul_cancel₀ hh.ne']
  have hr1 : r*h=Real.sqrt h := by
    dsimp [r]
    field_simp
    nlinarith [Real.sq_sqrt hh.le]
  have hb (u : ℝ) (hu2 : u^2=r^2) (huabs : |u|=r) :
      h*K*(|u|+u^2/2)≤K*(Real.sqrt T+1/2) := by
    rw [hu2,huabs]
    calc h*K*(r+r^2/2)=K*(Real.sqrt h+1/2) := by nlinarith [hr1,hr2]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (Real.sqrt_le_sqrt hT) le_rfl) hK
  have hp := (d.eulerStep_coordinate_mgf_bound ε K t h hε hh hbd hbc hell z v hv r).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb r rfl (abs_of_pos hr))))
  have hm := (d.eulerStep_coordinate_mgf_bound ε K t h hε hh hbd hbc hell z v hv (-r)).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hb (-r) (by ring) (by rw [abs_neg,abs_of_pos hr]))))
  have hf := third_lintegral_of_exp_bounds ((d.eulerStep t h).kernel z)
    (fun y : ℝ × ℝ => v.1*(y.1-z.1)+v.2*(y.2-z.2)) (by fun_prop)
    r B hr (Real.exp_pos _).le hp hm
  convert hf using 1
  congr 1
  have hr3 : r^3*h*Real.sqrt h=1 := by
    dsimp [r]
    have hs := Real.sq_sqrt hh.le
    have hs0 := (Real.sqrt_pos.2 hh).ne'
    field_simp
    nlinarith
  apply (eq_div_iff (ne_of_gt (pow_pos hr 3))).mpr
  change 12*B*h*Real.sqrt h*r^3=12*B
  calc 12*B*h*Real.sqrt h*r^3=12*B*(r^3*h*Real.sqrt h) := by ring
    _ = 12*B := by rw [hr3,mul_one]

theorem eulerStep_coordinate_third_moment (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z v : ℝ × ℝ) (hv : v=(1,0) ∨ v=(0,1)) :
    (∫y,|v.1*(y.1-z.1)+v.2*(y.2-z.2)|^3 ∂(d.eulerStep t h).kernel z) ≤
      12*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h := by
  have he := ofReal_integral_eq_lintegral_ofReal
    ((d.eulerStep t h).kernel_increment_projection_third_integrable z v)
    (ae_of_all _ (fun y => by positivity))
  have hb := d.eulerStep_coordinate_third_lintegral ε K T t h hε hK hh hT hbd hbc hell z v hv
  rw [←he] at hb
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hb

/-- The genuine two-dimensional increment has the same third-moment order. -/
theorem eulerStep_norm_third_moment (d : PlanarCoefficientField)
    (ε K T t h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h) (hT : h≤T)
    (hbd : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume.restrict (Ioc t (t+h)),∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (z : ℝ × ℝ) :
    (∫y,‖y-z‖^3 ∂(d.eulerStep t h).kernel z) ≤
      24*Real.exp (K*(Real.sqrt T+1/2))*h*Real.sqrt h := by
  have hi1 : Integrable (fun y : ℝ × ℝ => |y.1-z.1|^3) ((d.eulerStep t h).kernel z) := by
    simpa using (d.eulerStep t h).kernel_increment_projection_third_integrable z (1,0)
  have hi2 : Integrable (fun y : ℝ × ℝ => |y.2-z.2|^3) ((d.eulerStep t h).kernel z) := by
    simpa using (d.eulerStep t h).kernel_increment_projection_third_integrable z (0,1)
  have hm := integral_mono ((d.eulerStep t h).kernel_increment_norm_third_integrable z)
    (hi1.add hi2) (fun y => show ‖y-z‖^3 ≤ |y.1-z.1|^3+|y.2-z.2|^3 from by
      simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
      rcases le_total |y.1-z.1| |y.2-z.2| with hh | hh
      · rw [max_eq_right hh]; exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hh]; exact le_add_of_nonneg_right (by positivity))
  simp only [Pi.add_apply] at hm
  rw [integral_add hi1 hi2] at hm
  have h1 := d.eulerStep_coordinate_third_moment ε K T t h hε hK hh hT hbd hbc hell z (1,0) (Or.inl rfl)
  have h2 := d.eulerStep_coordinate_third_moment ε K T t h hε hK hh hT hbd hbc hell z (0,1) (Or.inr rfl)
  simp only [Prod.fst,Prod.snd,one_mul,zero_mul,add_zero,zero_add] at h1 h2
  linarith

end PlanarCoefficientField
end
end LSV
