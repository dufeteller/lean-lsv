import LSV.PlanarGaussianPathIncrementMoments

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace LSV
noncomputable section
namespace PlanarCoefficientField

/-- The actual cell-integrated Euler chain, interpolated in continuous
planar path space. -/
def eulerContinuousLaw (d : PlanarCoefficientField) (T : ℝ) (N : ℕ)
    (h : ℝ) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ) :=
  planarGaussianContinuousLaw (fun n=>d.eulerStep ((n:ℝ)*h) h) μ₀ T N h

theorem eulerContinuousLaw_initial (d : PlanarCoefficientField) (T : ℝ)
    (hT : 0≤T) (N : ℕ) (h : ℝ) (hh : h≠0) (μ₀ : ProbabilityMeasure (ℝ×ℝ)) :
    (d.eulerContinuousLaw T N h μ₀).map (fun f=>f ⟨0,⟨le_rfl,hT⟩⟩)=μ₀ :=
  planarGaussianContinuousLaw_initial _ μ₀ T hT N h hh

/-- The same fourth increment bound, for every pair of times, still on
the actual discrete probability before taking its continuous image. -/
theorem euler_polygonal_path_fourth (d : PlanarCoefficientField)
    (ε K h T : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1))
    (N : ℕ) (hcover : T≤(N:ℝ)*h) (s t : Icc (0:ℝ) T) :
    (∫⁻z,ENNReal.ofReal (((v.1*(planarPolygonalPath T N h z t).1+
      v.2*(planarPolygonalPath T N h z t).2)-
      (v.1*(planarPolygonalPath T N h z s).1+v.2*(planarPolygonalPath T N h z s).2))^4)
      ∂(d.eulerTrajectoryLaw h μ₀ : Measure (ℕ→ℝ×ℝ)))≤
      ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2) := by
  simp_rw [planarPolygonalPath_projection]
  rcases le_total s.1 t.1 with hst|hts
  · exact d.euler_polygonal_fourth_moment ε K h T hε hK hh hbd hbc hell μ₀ v hv N
      s t s.property.1 hst (t.property.2.trans hcover) t.property.2
  · have he:=d.euler_polygonal_fourth_moment ε K h T hε hK hh hbd hbc hell μ₀ v hv N
      t s t.property.1 hts (s.property.2.trans hcover) s.property.2
    convert he using 1
    · congr 1; funext z; congr 1; ring
    · congr 1; ring

/-- Fourth coordinate moments of the genuine continuous path law. -/
theorem eulerContinuousLaw_coordinate_fourth (d : PlanarCoefficientField)
    (ε K h T : ℝ) (hε : 0<ε) (hK : 0≤K) (hh : 0<h)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (v : ℝ×ℝ) (hv : v=(1,0) ∨ v=(0,1))
    (N : ℕ) (hcover : T≤(N:ℝ)*h) (s t : Icc (0:ℝ) T) :
    (∫⁻f,ENNReal.ofReal (((v.1*(f t).1+v.2*(f t).2)-
      (v.1*(f s).1+v.2*(f s).2))^4)
      ∂(d.eulerContinuousLaw T N h μ₀ : Measure C(Icc (0:ℝ) T,ℝ×ℝ)))≤
      ENNReal.ofReal (48*Real.exp (K*(Real.sqrt T+1/2))*(t.1-s.1)^2) := by
  rw [eulerContinuousLaw,planarGaussianContinuousLaw_fourth_identity _ _ _ _ _
    (fun z : ℝ×ℝ=>v.1*z.1+v.2*z.2) (by fun_prop)]
  exact d.euler_polygonal_path_fourth ε K h T hε hK hh hbd hbc hell μ₀ v hv N hcover s t

/-- Tightness is proved from the actual Gaussian kernels and bounded
coefficient fields, rather than postulated. No moment of μ₀ appears. -/
theorem eulerContinuousLaw_isTight {ι : Type*} (d : PlanarCoefficientField)
    (ε K T : ℝ) (hε : 0<ε) (hK : 0≤K) (hT : 0<T)
    (hbd : ∀ᵐs∂volume,∀i z,‖d.drift i (s,z)‖≤K)
    (hbc : ∀ᵐs∂volume,∀i z,‖d.covariance i (s,z)‖≤K)
    (hell : ∀ᵐs∂volume,∀z,∀u v : ℝ,
      ε*(u^2+v^2)≤d.covariance 0 (s,z)*u^2+2*d.covariance 1 (s,z)*u*v+
        d.covariance 2 (s,z)*v^2)
    (μ₀ : ProbabilityMeasure (ℝ×ℝ)) (N : ι→ℕ) (h : ι→ℝ)
    (hh : ∀i,0<h i) (hcover : ∀i,T≤(N i:ℝ)*h i) :
    IsTightMeasureSet (range (fun i=>(d.eulerContinuousLaw T (N i) (h i) μ₀ :
      Measure C(Icc (0:ℝ) T,ℝ×ℝ)))) := by
  apply planarGaussianContinuousLaw_isTight_of_polygonal_fourth
    (fun i n=>d.eulerStep ((n:ℝ)*h i) (h i)) μ₀ T hT N h (fun i=>(hh i).ne')
    (48*Real.exp (K*(Real.sqrt T+1/2))) (by positivity)
  · intro i s t
    simpa only [eulerTrajectoryLaw,Prod.fst,Prod.snd,one_mul,zero_mul,add_zero] using
      d.euler_polygonal_path_fourth ε K (h i) T hε hK (hh i) hbd hbc hell μ₀
        (1,0) (Or.inl rfl) (N i) (hcover i) s t
  · intro i s t
    simpa only [eulerTrajectoryLaw,Prod.fst,Prod.snd,one_mul,zero_mul,zero_add] using
      d.euler_polygonal_path_fourth ε K (h i) T hε hK (hh i) hbd hbc hell μ₀
        (0,1) (Or.inr rfl) (N i) (hcover i) s t

end PlanarCoefficientField
end
end LSV
