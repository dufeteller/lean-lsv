import LSV.PlanarGaussianPathMoments
import LSV.PlanarEulerIncrementMGF
import LSV.ScalarPolygonalMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section

/-- A deterministic linear projection commutes with interpolation. -/
theorem planarPolygonalPath_projection (v : ℝ×ℝ) (T : ℝ) (N : ℕ)
    (h : ℝ) (z : ℕ→ℝ×ℝ) (t : Icc (0:ℝ) T) :
    v.1*(planarPolygonalPath T N h z t).1+v.2*(planarPolygonalPath T N h z t).2=
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) t := by
  change v.1*scalarPolygonal N h (fun k=>(z k).1) t+
    v.2*scalarPolygonal N h (fun k=>(z k).2) t=_
  simp only [scalarPolygonal,mul_add,Finset.mul_sum]
  rw [show v.1*(z 0).1+(∑k∈Finset.range N,v.1*(scalarGridRamp k (t.1/h)*((z (k+1)).1-(z k).1)))+
    (v.2*(z 0).2+(∑k∈Finset.range N,v.2*(scalarGridRamp k (t.1/h)*((z (k+1)).2-(z k).2))))=
    (v.1*(z 0).1+v.2*(z 0).2)+
      ((∑k∈Finset.range N,v.1*(scalarGridRamp k (t.1/h)*((z (k+1)).1-(z k).1)))+
       (∑k∈Finset.range N,v.2*(scalarGridRamp k (t.1/h)*((z (k+1)).2-(z k).2)))) by ring]
  rw [←Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The projected polygonal increment is a deterministic weighted sum of
increments of the very same chain. -/
theorem planarPolygonal_projection_increment (v : ℝ×ℝ) (N : ℕ)
    (h s t : ℝ) (z : ℕ→ℝ×ℝ) :
    scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) t-
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) s=
    planarWeightedIncrement v (fun k=>scalarGridRamp k (t/h)-scalarGridRamp k (s/h)) N z := by
  rw [scalarPolygonal_sub]
  apply Finset.sum_congr rfl
  intro k hk
  dsimp [planarWeightedIncrement]
  ring

namespace PlanarCoefficientField

/-- The exponential increment estimate for the actual polygonal Euler
paths, with no moment assumption on their starting position. -/
theorem euler_polygonal_increment_mgf (d : PlanarCoefficientField)
    (ε K h : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1))
    (N : ℕ) (s t r : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤(N:ℝ)*h) :
    (∫⁻z,ENNReal.ofReal (Real.exp (r*(
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) t-
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) s)))
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal (Real.exp (K*(|r|+r^2/2)*(t-s))) := by
  let w:=fun k=>scalarGridRamp k (t/h)-scalarGridRamp k (s/h)
  have hw:=scalarPolygonal_weights N h hh s t hs hst ht
  simp_rw [planarPolygonal_projection_increment]
  apply (d.eulerTrajectoryLaw_weighted_coordinate_mgf ε K h hε hh hbd hbc hell μ₀ v hv w r N).trans
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  calc (∑k∈Finset.range N,h*K*(|r*w k|+(r*w k)^2/2))
      ≤∑k∈Finset.range N,(h*K*(|r|+r^2/2))*w k := by
        apply Finset.sum_le_sum
        intro k hk
        have hwk : 0≤w k ∧ w k≤1:=hw.1 k
        have hw2 : (w k)^2≤w k:=by nlinarith [hwk.1,hwk.2]
        have hrw:=mul_le_mul_of_nonneg_left hw2 (sq_nonneg r)
        rw [mul_pow,abs_mul,abs_of_nonneg hwk.1]
        have hz:=mul_le_mul_of_nonneg_left hrw (mul_nonneg hh.le hK)
        nlinarith
    _ = K*(|r|+r^2/2)*(t-s) := by
      rw [←Finset.mul_sum]
      change _*(∑k∈Finset.range N,(scalarGridRamp k (t/h)-scalarGridRamp k (s/h)))=_
      rw [hw.2.1]
      field_simp

/-- Uniform fourth increment control derived from the actual Gaussian
kernels. Only the drift/covariance bounds enter its constant. -/
theorem euler_polygonal_fourth_moment (d : PlanarCoefficientField)
    (ε K h T : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1))
    (N : ℕ) (s t : ℝ) (hs : 0≤s) (hst : s≤t) (ht : t≤(N:ℝ)*h) (htT : t≤T) :
    (∫⁻z,ENNReal.ofReal ((
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) t-
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) s)^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t-s)^2) := by
  rcases eq_or_lt_of_le hst with heq|hlt
  · subst t; simp
  have hδ : 0<t-s:=sub_pos.mpr hlt
  have hroot : 0<Real.sqrt (t-s):=Real.sqrt_pos.2 hδ
  let r:=(Real.sqrt (t-s))⁻¹
  let B:=Real.exp (K*(Real.sqrt T+1/2))
  have hr : 0<r:=inv_pos.mpr hroot
  have hr2 : r^2*(t-s)=1:=by
    dsimp [r]
    rw [inv_pow,Real.sq_sqrt hδ.le,inv_mul_cancel₀ hδ.ne']
  have hr1 : r*(t-s)=Real.sqrt (t-s):=by
    dsimp [r]
    field_simp
    nlinarith [Real.sq_sqrt hδ.le]
  have hb (u : ℝ) (hu2 : u^2=r^2) (huabs : |u|=r) :
      K*(|u|+u^2/2)*(t-s)≤K*(Real.sqrt T+1/2):=by
    rw [hu2,huabs]
    calc K*(r+r^2/2)*(t-s)=K*(Real.sqrt (t-s)+1/2):=by
          nlinarith [hr2,hr1]
      _≤_:=by
        apply mul_le_mul_of_nonneg_left _ hK
        have he:=Real.sqrt_le_sqrt (show t-s≤T by linarith)
        linarith
  have hp:=(d.euler_polygonal_increment_mgf ε K h hε hK hh hbd hbc hell μ₀ v hv N s t r hs hst ht).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hb r rfl (abs_of_pos hr))))
  have hm:=(d.euler_polygonal_increment_mgf ε K h hε hK hh hbd hbc hell μ₀ v hv N s t (-r) hs hst ht).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hb (-r) (by ring) (by rw [abs_neg,abs_of_pos hr]))))
  have hX : Measurable (fun z : ℕ→ℝ×ℝ=>
    scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) t-
      scalarPolygonal N h (fun k=>v.1*(z k).1+v.2*(z k).2) s):=by
    have hp : Continuous (fun z : ℕ→ℝ×ℝ=>fun k=>v.1*(z k).1+v.2*(z k).2):=by fun_prop
    exact (((scalarPolygonal_joint_continuous N h).comp (hp.prodMk continuous_const)).sub
      ((scalarPolygonal_joint_continuous N h).comp (hp.prodMk continuous_const))).measurable
  have hf:=fourth_lintegral_of_exp_bounds (d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ))
    _ hX r B hr (Real.exp_pos _).le hp hm
  convert hf using 1
  congr 1
  have hr4 : r^4*(t-s)^2=1:=by nlinarith [sq_nonneg (r^2*(t-s)-1)]
  apply (eq_div_iff (ne_of_gt (pow_pos hr 4))).mpr
  change 48*B*(t-s)^2*r^4=48*B
  calc 48*B*(t-s)^2*r^4=48*B*(r^4*(t-s)^2):=by ring
    _=48*B:=by rw [hr4,mul_one]

end PlanarCoefficientField
end
end LSV
