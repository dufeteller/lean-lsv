import LSV.ScalarEulerGeneratorResidual
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction ContDiff
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
    HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
include hK hD hDD hb hsec hc

/-- The complete compact-test residual vanishes under the actual Euler path
laws. The generator integral uses the original Borel-in-time coefficient. -/
theorem scalarEuler_generator_residual_tendsto
    (μ₀ : ProbabilityMeasure ℝ) (t : Icc (0:ℝ) d.T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₀ B₂ B₃ Bg : ℝ)
    (hB₀ : ∀ x,|φ x|≤B₀) (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃)
    (hgB : ∀ x,|iteratedDeriv 2 φ x-deriv φ x|≤Bg)
    (Kφ Kg : ℝ≥0) (hφLip : LipschitzWith Kφ φ)
    (hgLip : LipschitzWith Kg (fun x=>iteratedDeriv 2 φ x-deriv φ x)) :
    Tendsto (fun n=>∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
      scalarPathAction (extendedFactorDiffusion d.T d.amin d.a)
        (fun x=>iteratedDeriv 2 φ x-deriv φ x) d.T hT.le t z
      ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀ : Measure C(Icc (0:ℝ) d.T,ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  let g := fun x=>iteratedDeriv 2 φ x-deriv φ x
  let a := extendedFactorDiffusion d.T d.amin d.a
  let C₀ := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))
  let E := fun n=>d.T*(2*B₃*Real.exp (d.amax/2*(1+Real.sqrt d.T))*Real.sqrt (d.scalarEulerMesh n)+
    B₂*d.amax^2*d.scalarEulerMesh n/8)
  let Eφ := fun n=>(Kφ:ℝ)*Real.sqrt (Real.sqrt (C₀*(d.scalarEulerMesh n)^2))
  let EA := fun n=>(d.amax*Bg/2)*d.scalarEulerMesh n+((L:ℝ)*Bg+d.amax*(Kg:ℝ))/2*
    Real.sqrt (Real.sqrt (C₀*d.T^4*(d.scalarEulerMesh n)^2))
  have hE0 : Tendsto E atTop (𝓝 0) :=
    d.scalarEulerKernel_generator_budget_tendsto B₂ B₃ d.scalarEulerMesh d.scalarEulerMesh_tendsto_zero
  have hEφ0 : Tendsto Eφ atTop (𝓝 0) := by
    simpa [Eφ] using (((d.scalarEulerMesh_tendsto_zero.pow 2).const_mul C₀).sqrt.sqrt).const_mul (Kφ:ℝ)
  have hEA0 : Tendsto EA atTop (𝓝 0) := by
    have he := (((d.scalarEulerMesh_tendsto_zero.pow 2).const_mul (C₀*d.T^4)).sqrt.sqrt).const_mul
      (((L:ℝ)*Bg+d.amax*(Kg:ℝ))/2)
    simpa [EA] using (d.scalarEulerMesh_tendsto_zero.const_mul (d.amax*Bg/2)).add he
  have hAc (u : Icc (0:ℝ) d.T) : Continuous (scalarPathAction a g d.T hT.le u) :=
    d.original_scalar_path_action_continuous hT.le D DD K hK hD hDD hb hsec hc
      g Bg Kg hgB hgLip u u.2.1
  have hAm : Measurable a := extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable
  have haB (sx : ℝ × ℝ) : |a sx|≤d.amax := by
    have he := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have hobs : StronglyMeasurable (fun z : C(Icc (0:ℝ) d.T,ℝ)=>φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
      scalarPathAction a g d.T hT.le t z) :=
    by
      have hφc := hφ.continuous
      have hact := hAc t
      exact (show Continuous _ by fun_prop).stronglyMeasurable
  have hbound (n : ℕ) : |∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
      scalarPathAction a g d.T hT.le t z
      ∂(d.scalarEulerContinuousLaw (n+1) (d.scalarEulerMesh n) μ₀ : Measure C(Icc (0:ℝ) d.T,ℝ))|
      ≤E n+Eφ n+EA n := by
    let h := d.scalarEulerMesh n
    let j := d.scalarEulerRightIndex n t
    let poly := scalarPolygonalPath d.T (n+1) h
    let μ := (d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))
    let A := fun z : ℕ → ℝ=>scalarPathAction a g d.T hT.le t (poly z)
    let R := fun z : ℕ → ℝ=>φ (z j)-φ (z 0)-d.scalarEulerFrozenAction g h j z
    let U := fun z : ℕ → ℝ=>φ (poly z t)-φ (z j)
    let V := fun z : ℕ → ℝ=>A z-d.scalarEulerFrozenAction g h j z
    have hh : 0<h := d.scalarEulerMesh_pos hT n
    have hpm := scalarPolygonalPath_measurable d.T (n+1) h
    have hφm := hφ.continuous.measurable
    have h₁ (k : ℕ) : Integrable (fun z : ℕ → ℝ=>φ (z k)) μ := by
      apply Integrable.mono' (integrable_const B₀) (hφm.comp (measurable_pi_apply k)).aestronglyMeasurable
      exact ae_of_all _ (fun z=>hB₀ _)
    have h₂ : Integrable (fun z : ℕ → ℝ=>φ (poly z t)) μ := by
      apply Integrable.mono' (integrable_const B₀)
        (hφm.comp ((ContinuousMap.measurable_eval t).comp hpm)).aestronglyMeasurable
      exact ae_of_all _ (fun z=>hB₀ _)
    have hF := d.scalarEulerFrozenAction_integrable g hgLip.continuous.measurable Bg hgB h hh μ₀ j
    have hA : Integrable A μ := by
      apply Integrable.mono' (integrable_const (t.1*d.amax*Bg/2))
        ((hAc t).measurable.comp hpm).aestronglyMeasurable
      exact ae_of_all _ (fun z=>scalarPathAction_bound a g d.amax Bg haB hgB d.T hT.le t t.2.1 (poly z))
    have hRi : Integrable R μ := ((h₁ j).sub (h₁ 0)).sub hF
    have hUi : Integrable U μ := h₂.sub (h₁ j)
    have hVi : Integrable V μ := hA.sub hF
    have hpoly0 (z : ℕ → ℝ) : poly z ⟨0,⟨le_rfl,hT.le⟩⟩=z 0 := by
      simpa [poly,scalarPolygonalPath] using scalarPolygonal_grid (n+1) 0 (Nat.zero_le _) h hh.ne' z
    change |∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-scalarPathAction a g d.T hT.le t z ∂μ.map poly|≤_
    rw [integral_map_of_stronglyMeasurable hpm hobs]
    have he : (∫ z,φ (poly z t)-φ (poly z ⟨0,⟨le_rfl,hT.le⟩⟩)-A z ∂μ)=
        (∫ z,R z ∂μ)+(∫ z,U z ∂μ)-(∫ z,V z ∂μ) := by
      have he' : (fun z=>φ (poly z t)-φ (poly z ⟨0,⟨le_rfl,hT.le⟩⟩)-A z)=
          (fun z=>R z+U z-V z) := by
        funext z; rw [hpoly0]; dsimp [R,U,V]; ring
      rw [he',integral_sub (f:=fun z=>R z+U z) (g:=V) (hRi.add hUi) hVi,
        integral_add (f:=R) (g:=U) hRi hUi]
    change |∫ z,φ (poly z t)-φ (poly z ⟨0,⟨le_rfl,hT.le⟩⟩)-A z ∂μ|≤_
    rw [he]
    have hmeshT : h≤d.T := by
      rw [← d.scalarEulerMesh_covers n]
      have hn : (1:ℝ)≤(n+1:ℕ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hR := d.scalarEuler_discrete_generator_residual_bound h hh hmeshT μ₀ j
      (d.scalarEulerRightTime hT n t).2.2 φ hφ B₀ B₂ B₃ Bg hB₀ hB₂ hB₃ hgB
    have hU := d.scalarEuler_test_value_error hT μ₀ n t φ Kφ hφLip B₀ hB₀
    have hV := d.scalarEuler_generator_action_consistency hT L hL g Bg Kg hgB hgLip μ₀ n t hAc
    have hUn := norm_integral_le_integral_norm U (μ:=μ)
    have hVn := norm_integral_le_integral_norm V (μ:=μ)
    simp only [Real.norm_eq_abs] at hUn hVn
    have hUb : |∫ z,U z ∂μ|≤Eφ n := hUn.trans hU
    have hVb : |∫ z,V z ∂μ|≤EA n := hVn.trans hV
    exact (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by
      change _≤E n+Eφ n+EA n
      have hRb : |∫ z,R z ∂μ|≤E n := hR
      linarith))
  exact squeeze_zero_norm (fun n=>by simpa only [Real.norm_eq_abs] using hbound n)
    (by simpa using (hE0.add hEφ0).add hEA0)

/-- The same subsequential Euler limit satisfies the generator identity.
The identity is proved from the discrete transitions, not assumed of P. -/
theorem scalarEuler_limit_generator_identity
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P))
    (t : Icc (0:ℝ) d.T)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 3 φ) (B₀ B₂ B₃ Bg : ℝ)
    (hB₀ : ∀ x,|φ x|≤B₀) (hB₂ : ∀ x,|iteratedDeriv 2 φ x|≤B₂)
    (hB₃ : ∀ x,|iteratedDeriv 3 φ x|≤B₃)
    (hgB : ∀ x,|iteratedDeriv 2 φ x-deriv φ x|≤Bg)
    (Kφ Kg : ℝ≥0) (hφLip : LipschitzWith Kφ φ)
    (hgLip : LipschitzWith Kg (fun x=>iteratedDeriv 2 φ x-deriv φ x)) :
    (∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
      scalarPathAction (extendedFactorDiffusion d.T d.amin d.a)
        (fun x=>iteratedDeriv 2 φ x-deriv φ x) d.T hT.le t z
      ∂(P : Measure C(Icc (0:ℝ) d.T,ℝ)))=0 := by
  let g := fun x=>iteratedDeriv 2 φ x-deriv φ x
  let a := extendedFactorDiffusion d.T d.amin d.a
  let f : C(Icc (0:ℝ) d.T,ℝ) → ℝ := fun z=>φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
    scalarPathAction a g d.T hT.le t z
  have hA := d.original_scalar_path_action_continuous hT.le D DD K hK hD hDD hb hsec hc
    g Bg Kg hgB hgLip t t.2.1
  have hφc := hφ.continuous
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have haB (sx : ℝ × ℝ) : |a sx|≤d.amax := by
    have he := local_variance_time_extension_bounds d.T d.amin d.amax d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  let C := 2*B₀+t.1*d.amax*Bg/2
  have hfb (z : C(Icc (0:ℝ) d.T,ℝ)) : |f z|≤C := by
    have hAb := scalarPathAction_bound a g d.amax Bg haB hgB d.T hT.le t t.2.1 z
    have h1 := abs_sub (φ (z t)) (φ (z ⟨0,⟨le_rfl,hT.le⟩⟩))
    have h2 := abs_sub (φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)) (scalarPathAction a g d.T hT.le t z)
    dsimp [f,C]
    linarith [hB₀ (z t),hB₀ (z ⟨0,⟨le_rfl,hT.le⟩⟩)]
  let F : C(Icc (0:ℝ) d.T,ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f,hfc⟩ (2*C)
    (fun z w=>by
      change |f z-f w|≤2*C
      exact (abs_sub _ _).trans (by linarith [hfb z,hfb w]))
  have hlim := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).continuousAt.tendsto.comp hp
  have hz := (d.scalarEuler_generator_residual_tendsto hT D DD K hK hD hDD hb hsec hc
    μ₀ t φ hφ B₀ B₂ B₃ Bg hB₀ hB₂ hB₃ hgB Kφ Kg hφLip hgLip).comp hσ.tendsto_atTop
  exact tendsto_nhds_unique hlim hz

end OriginalRegularity

theorem smooth_compact_test_lipschitz (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) : ∃ Kφ : ℝ≥0,LipschitzWith Kφ φ := by
  obtain ⟨B,hB⟩ := (contDiff_infty_iff_deriv.mp hφ).2.continuous.bounded_above_of_compact_support hk.deriv
  let L : ℝ≥0 := ⟨max B 0,le_max_right _ _⟩
  refine ⟨L,lipschitzWith_of_nnnorm_deriv_le (hφ.differentiable (by simp)) (fun x=>?_)⟩
  apply NNReal.coe_le_coe.mp
  exact (hB x).trans (le_max_left B 0)

section OriginalRegularity
variable (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
  (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
  (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
  (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
    HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
    HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
  (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
include hK hD hDD hb hsec hc

/-- The ordinary compact smooth tests of the book are admissible: every
auxiliary test bound and Lipschitz constant is derived here. -/
theorem scalarEuler_limit_compact_test_identity
    (μ₀ : ProbabilityMeasure ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ))
    (hp : Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P))
    (t : Icc (0:ℝ) d.T) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    (∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
      scalarPathAction (extendedFactorDiffusion d.T d.amin d.a)
        (fun x=>deriv (deriv φ) x-deriv φ x) d.T hT.le t z
      ∂(P : Measure C(Icc (0:ℝ) d.T,ℝ)))=0 := by
  have h₁ := (contDiff_infty_iff_deriv.mp hφ).2
  have h₂ := (contDiff_infty_iff_deriv.mp h₁).2
  have h₃ := (contDiff_infty_iff_deriv.mp h₂).2
  let g := fun x=>deriv (deriv φ) x-deriv φ x
  have hgc : ContDiff ℝ ∞ g := h₂.sub h₁
  have hgk : HasCompactSupport g := hk.deriv.deriv.sub hk.deriv
  obtain ⟨B₀,hB₀⟩ := hφ.continuous.bounded_above_of_compact_support hk
  obtain ⟨B₂,hB₂⟩ := h₂.continuous.bounded_above_of_compact_support hk.deriv.deriv
  obtain ⟨B₃,hB₃⟩ := h₃.continuous.bounded_above_of_compact_support hk.deriv.deriv.deriv
  obtain ⟨Bg,hBg⟩ := hgc.continuous.bounded_above_of_compact_support hgk
  obtain ⟨Kφ,hKφ⟩ := smooth_compact_test_lipschitz φ hφ hk
  obtain ⟨Kg,hKg⟩ := smooth_compact_test_lipschitz g hgc hgk
  have he := d.scalarEuler_limit_generator_identity hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp t
    φ (hφ.of_le (by simp)) B₀ B₂ B₃ Bg
    (fun x=>by simpa only [Real.norm_eq_abs] using hB₀ x)
    (fun x=>by simpa [iteratedDeriv_succ,Real.norm_eq_abs] using hB₂ x)
    (fun x=>by simpa [iteratedDeriv_succ,Real.norm_eq_abs] using hB₃ x)
    (fun x=>by simpa [g,iteratedDeriv_succ,Real.norm_eq_abs] using hBg x)
    Kφ Kg hKφ (by simpa [g,iteratedDeriv_succ] using hKg)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using he

/-- Existence of a continuous-path probability satisfying all the scalar
generator identities, from the original coefficients and any initial law. -/
theorem scalarEuler_exists_fokkerPlanck_path_law (μ₀ : ProbabilityMeasure ℝ) :
    ∃ P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ),∃ σ : ℕ → ℕ,
      StrictMono σ ∧
      Tendsto (fun n=>d.scalarEulerContinuousLaw (σ n+1) (d.scalarEulerMesh (σ n)) μ₀) atTop (𝓝 P) ∧
      P.map (fun z=>z ⟨0,⟨le_rfl,hT.le⟩⟩)=μ₀ ∧
      ∀ (t : Icc (0:ℝ) d.T) (φ : ℝ → ℝ),ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ z,φ (z t)-φ (z ⟨0,⟨le_rfl,hT.le⟩⟩)-
        scalarPathAction (extendedFactorDiffusion d.T d.amin d.a)
          (fun x=>deriv (deriv φ) x-deriv φ x) d.T hT.le t z
        ∂(P : Measure C(Icc (0:ℝ) d.T,ℝ)))=0 := by
  obtain ⟨P,σ,hσ,hp,h0,-⟩ := d.scalarEuler_exists_continuous_path_limit hT μ₀
  exact ⟨P,σ,hσ,hp,h0,fun t φ hφ hk=>
    d.scalarEuler_limit_compact_test_identity hT D DD K hK hD hDD hb hsec hc μ₀ σ hσ P hp t φ hφ hk⟩

end OriginalRegularity
end OriginalLSVCoefficientValues
end
end LSV
