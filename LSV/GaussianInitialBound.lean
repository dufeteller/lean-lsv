import LSV.ExponentialMomentPassage
import Mathlib.Probability.Distributions.Gaussian.Real

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology NNReal
set_option autoImplicit false
namespace LSV
noncomputable section

theorem standard_gaussian_quarter_square :
    Integrable (fun x : ℝ => Real.exp (x^2/4)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp (x^2/4) ∂gaussianReal 0 1)=
      (Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ)) := by
  have he : (fun x : ℝ => gaussianPDFReal 0 1 x*Real.exp (x^2/4))=
      fun x => (Real.sqrt (2*Real.pi))⁻¹*Real.exp (-(1/4:ℝ)*x^2) := by
    funext x
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
    congr 2; ring
  have hi := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  have hpdf : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x*Real.exp (x^2/4)) volume := by
    rw [he]; exact hi
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1:ℝ≥0)≠0)]
    apply (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mpr
    simpa using hpdf
  · rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0)≠0)]
    change (∫ x : ℝ, gaussianPDFReal 0 1 x*Real.exp (x^2/4))=_
    rw [he,integral_const_mul,integral_gaussian]

/-- Common initial majorant for a Gaussian of shrinking variance. We
choose lambda(0)=1/2, which is a free Lyapunov-test parameter, not an
additional assumption on the model. -/
theorem shrinking_gaussian_initial_bound (y₀ ε : ℝ) (hε : 0≤ε) (hεmax : ε≤1/4) :
    Integrable (fun x : ℝ => Real.exp ((1+(y₀+Real.sqrt ε*x)^2)/2)) (gaussianReal 0 1) ∧
    (∫ x : ℝ, Real.exp ((1+(y₀+Real.sqrt ε*x)^2)/2) ∂gaussianReal 0 1)≤
      Real.exp (1/2+y₀^2)*
        ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  have hs := Real.sq_sqrt hε
  have hb (x : ℝ) : (1+(y₀+Real.sqrt ε*x)^2)/2≤(1/2+y₀^2)+x^2/4 := by
    have hn := sq_nonneg (y₀-Real.sqrt ε*x)
    have he : (Real.sqrt ε*x)^2=ε*x^2 := by rw [mul_pow,hs]
    have hx := mul_le_mul_of_nonneg_right hεmax (sq_nonneg x)
    nlinarith
  have hc (x : ℝ) : Real.exp ((1+(y₀+Real.sqrt ε*x)^2)/2)≤
      Real.exp (1/2+y₀^2)*Real.exp (x^2/4) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hb x)
  have hi := standard_gaussian_quarter_square.1.const_mul (Real.exp (1/2+y₀^2))
  have hm : AEStronglyMeasurable (fun x : ℝ => Real.exp ((1+(y₀+Real.sqrt ε*x)^2)/2))
      (gaussianReal 0 1) := by fun_prop
  have hsmall : Integrable (fun x : ℝ => Real.exp ((1+(y₀+Real.sqrt ε*x)^2)/2))
      (gaussianReal 0 1) := by
    apply hi.mono' hm
    exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hc x)
  refine ⟨hsmall,?_⟩
  have hh := integral_mono_ae hsmall hi (ae_of_all _ hc)
  rw [integral_const_mul,standard_gaussian_quarter_square.2] at hh
  exact hh

/-- Uniform initial bound for the pushforward of the product Gaussian to
the torus. Both price and factor are mollified; the price coordinate does
not enter the bound. The period is absent from its right-hand side. -/
theorem torus_product_gaussian_initial_bound
    (Lx Ly x₀ y₀ ε ω : ℝ) (hε : 0≤ε) (hεmax : ε≤1/4) (hω : 0<ω)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z : ℝ × ℝ, H (normalizedTorusPoint Lx Ly z)=factorPeriodicU ω z.2) :
    let P := fun z : ℝ × ℝ => normalizedTorusPoint Lx Ly
      (x₀+Real.sqrt ε*z.1,y₀+Real.sqrt ε*z.2)
    let μ := Measure.map P ((gaussianReal 0 1).prod (gaussianReal 0 1))
    Integrable (fun z => Real.exp (H z/2)) μ ∧
    (∫ z, Real.exp (H z/2) ∂μ)≤Real.exp (1/2+y₀^2)*
      ((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  dsimp only
  let P := fun z : ℝ × ℝ => normalizedTorusPoint Lx Ly
    (x₀+Real.sqrt ε*z.1,y₀+Real.sqrt ε*z.2)
  have hP : Continuous P := (normalizedTorusPoint_continuous Lx Ly).comp (by fun_prop)
  have ht : Continuous (fun z => Real.exp (H z/2)) := by fun_prop
  have hb (z : ℝ × ℝ) : Real.exp (H (P z)/2)≤
      Real.exp ((1+(y₀+Real.sqrt ε*z.2)^2)/2) := by
    dsimp [P]
    rw [hH]
    exact Real.exp_le_exp.mpr (by linarith [factorPeriodicU_upper ω (y₀+Real.sqrt ε*z.2) hω])
  have hi := (shrinking_gaussian_initial_bound y₀ ε hε hεmax).1.comp_snd (gaussianReal 0 1)
  have hsmall : Integrable (fun z => Real.exp (H (P z)/2))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    apply hi.mono' (ht.comp hP).aestronglyMeasurable
    exact ae_of_all _ (fun z => by simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hb z)
  constructor
  · exact (integrable_map_measure ht.aestronglyMeasurable hP.measurable.aemeasurable).mpr hsmall
  · rw [integral_map_of_stronglyMeasurable hP.measurable ht.stronglyMeasurable]
    have hh := integral_mono_ae hsmall hi (ae_of_all _ hb)
    rw [integral_fun_snd (fun y : ℝ => Real.exp ((1+(y₀+Real.sqrt ε*y)^2)/2))] at hh
    simpa using hh.trans (by simpa using (shrinking_gaussian_initial_bound y₀ ε hε hεmax).2)

namespace SelectedFiniteDensitySequence
variable {g : SmoothPeriodicScalarCurve} (S : SelectedFiniteDensitySequence g)

/-- Transfer of the explicit Gaussian estimate through the proved actual
initial-trace identity. The displayed initial-law equality is construction
data to discharge when building the growing Gaussian family; it is not
an assumption of a moment bound or of an entropy estimate. -/
theorem actual_gaussian_initial_bound (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (x₀ y₀ ε ω : ℝ)
    (hε : 0≤ε) (hεmax : ε≤1/4) (hω : 0<ω)
    (H : C(UnitAddTorus (Fin 2),ℝ))
    (hH : ∀ z : ℝ × ℝ, H (normalizedTorusPoint g.initial.Lx g.initial.Ly z)=factorPeriodicU ω z.2)
    (hinit : (g.initialTorusLaw : Measure (UnitAddTorus (Fin 2)))=
      Measure.map (fun z : ℝ × ℝ => normalizedTorusPoint g.initial.Lx g.initial.Ly
        (x₀+Real.sqrt ε*z.1,y₀+Real.sqrt ε*z.2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1))) :
    Integrable (fun z => Real.exp (H z/2))
      (S.torusLawReal hg L 0 : Measure (UnitAddTorus (Fin 2))) ∧
    (∫ z, Real.exp (H z/2) ∂(S.torusLawReal hg L 0 : Measure (UnitAddTorus (Fin 2))))≤
      Real.exp (1/2+y₀^2)*((Real.sqrt (2*Real.pi))⁻¹*Real.sqrt (Real.pi/(1/4:ℝ))) := by
  rw [S.torusLawReal_initial_eq hg L,hinit]
  exact torus_product_gaussian_initial_bound g.initial.Lx g.initial.Ly x₀ y₀ ε ω hε hεmax hω H hH
end SelectedFiniteDensitySequence
end
end LSV
