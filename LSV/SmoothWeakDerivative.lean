import LSV.WeightedDistribution
import Mathlib.Analysis.Normed.Group.Bounded

open MeasureTheory Set
open scoped ContDiff
namespace LSV
noncomputable section

/-- Every smooth compactly supported test is included, not a selected family
whose density would need to be an additional analytic premise. -/
def smoothCompactTests : Submodule ℝ ((ℝ × ℝ) → ℝ) where
  carrier := {φ | ContDiff ℝ ∞ φ ∧ HasCompactSupport φ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  smul_mem' r φ hφ := ⟨contDiff_const.smul hφ.1, by
    convert hφ.2.smul_left (f := fun _ => r) using 1⟩

instance : CoeFun smoothCompactTests (fun _ => (ℝ × ℝ) → ℝ) := ⟨fun φ => φ.val⟩

def smoothTestValue : smoothCompactTests →ₗ[ℝ] ((ℝ × ℝ) → ℝ) :=
  smoothCompactTests.subtype

/-- The derivative of a test is the actual Frechet derivative in direction v. -/
def smoothTestDerivative (v : ℝ × ℝ) :
    smoothCompactTests →ₗ[ℝ] ((ℝ × ℝ) → ℝ) where
  toFun φ x := fderiv ℝ (φ : (ℝ × ℝ) → ℝ) x v
  map_add' φ ψ := by
    funext x
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v)
      (fderiv_add (φ.property.1.differentiable (by simp) x)
        (ψ.property.1.differentiable (by simp) x))
  map_smul' r φ := by
    funext x
    simp only [RingHom.id_apply]
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ => L v)
      (fderiv_const_smul (φ.property.1.differentiable (by simp) x) r)

/-- Boundedness of smooth compact tests makes their weighted L² membership
follow from the existing L¹ coefficient bound. It is not a new assumption. -/
theorem smooth_test_weighted_memLp (μ : Measure (ℝ × ℝ))
    (c : (ℝ × ℝ) → ℝ) (hc : Integrable c μ)
    (hc0 : ∀ᵐ x ∂μ, 0 ≤ c x) (φ : smoothCompactTests) :
    MemLp (φ : (ℝ × ℝ) → ℝ) 2 (μ.withDensity (fun x => ENNReal.ofReal (c x))) := by
  apply (memLp_two_iff_integrable_sq φ.property.1.continuous.aestronglyMeasurable).mpr
  apply (integrable_weighted_measure c _ hc.aemeasurable hc0).mpr
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  apply hc.mul_bdd (c := C^2) (φ.property.1.continuous.pow 2).aestronglyMeasurable
  exact ae_of_all _ (fun x => by simpa only [Pi.pow_apply, norm_pow] using pow_le_pow_left₀ (norm_nonneg _) (hC x) 2)

theorem smooth_test_derivative_integrable (μ : Measure (ℝ × ℝ))
    (p : (ℝ × ℝ) → ℝ) (hp : Integrable p μ)
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    Integrable (fun x => p x*smoothTestDerivative v φ x) μ := by
  have hs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk : HasCompactSupport (smoothTestDerivative v φ) := φ.property.2.fderiv_apply ℝ v
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuous hs.continuous
  exact hp.mul_bdd hs.continuous.aestronglyMeasurable (ae_of_all _ hC)

/-- A genuine weak directional derivative, tested against every C-infinity
compactly supported function, obtained from finite weighted Fisher dual energy.
This works on arbitrary measures on R², in particular volume or a restricted
domain; weak derivative here means the displayed integration-by-parts identity. -/
theorem smooth_distributional_fisher_identification
    (p c : (ℝ × ℝ) → ℝ) (hp : Integrable p volume)
    (hc : Integrable c volume) (hc0 : ∀ᵐ x ∂volume, 0 ≤ c x)
    (v : ℝ × ℝ)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ x, p x*smoothTestDerivative v φ x)-(∫ x, c x*(φ x)^2)))) :
    ∃ G : (ℝ × ℝ) → ℝ, Integrable G volume ∧
      Integrable (fun x => (G x)^2/c x) volume ∧
      (∀ φ : smoothCompactTests, (∫ x, G x*φ x) =
        -(∫ x, p x*smoothTestDerivative v φ x)) ∧
      (∀ x, c x = 0 → G x = 0) ∧
      (∫ x, (G x)^2/c x) = sSup (Set.range (fun φ : smoothCompactTests =>
        -2*(∫ x, p x*smoothTestDerivative v φ x)-(∫ x, c x*(φ x)^2))) := by
  exact distributional_fisher_identification p c smoothTestValue (smoothTestDerivative v)
    hc.aemeasurable hc0 hc (smooth_test_weighted_memLp volume c hc hc0)
    (smooth_test_derivative_integrable volume p hp v) hb
/-- The centered distribution uses the actual test derivative plus the score
shift R. No derivative of R is taken. -/
def smoothShiftedTestDerivative (v : ℝ × ℝ) (R : (ℝ × ℝ) → ℝ) :
    smoothCompactTests →ₗ[ℝ] ((ℝ × ℝ) → ℝ) :=
  smoothTestDerivative v +
    { toFun := fun φ x => R x*φ x
      map_add' := by intros; ext x; simp only [Submodule.coe_add, Pi.add_apply]; ring
      map_smul' := by intros; ext x; simp only [Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring }

/-- A bounded centered dual energy produces an ordinary L¹ weak derivative D,
with precisely the quotient energy of D-Rp. R may be a measurable scalar
score/conditional centering field; no smoothness or lower bound on R is used.
Integrability of Rp is an analytic estimate to be supplied by the construction,
not an extra assumption on the original LSV coefficients. -/
theorem centered_weak_derivative_identification
    (p c R : (ℝ × ℝ) → ℝ) (hp : Integrable p volume)
    (hc : Integrable c volume) (hc0 : ∀ᵐ x ∂volume, 0 ≤ c x)
    (hRp : Integrable (fun x => R x*p x) volume) (v : ℝ × ℝ)
    (hb : BddAbove (Set.range (fun φ : smoothCompactTests =>
      -2*(∫ x, p x*smoothShiftedTestDerivative v R φ x)-(∫ x, c x*(φ x)^2)))) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      Integrable (fun x => (D x-R x*p x)^2/c x) volume ∧
      (∀ φ : smoothCompactTests, (∫ x, D x*φ x) =
        -(∫ x, p x*smoothTestDerivative v φ x)) ∧
      (∫ x, (D x-R x*p x)^2/c x) = sSup (Set.range (fun φ : smoothCompactTests =>
        -2*(∫ x, p x*smoothShiftedTestDerivative v R φ x)-(∫ x, c x*(φ x)^2))) := by
  have htest (φ : smoothCompactTests) : Integrable (fun x => (R x*p x)*φ x) volume := by
    obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    exact hRp.mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hi (φ : smoothCompactTests) :
      Integrable (fun x => p x*smoothShiftedTestDerivative v R φ x) volume := by
    convert (smooth_test_derivative_integrable volume p hp v φ).add (htest φ) using 1
    ext x
    change p x*(smoothTestDerivative v φ x+R x*φ x) = _
    simp only [Pi.add_apply]
    ring
  obtain ⟨G,hGi,hGe,hG,hzero,he⟩ := distributional_fisher_identification p c
    smoothTestValue (smoothShiftedTestDerivative v R) hc.aemeasurable hc0 hc
    (smooth_test_weighted_memLp volume c hc hc0) hi hb
  have heq : (fun x => (G x+R x*p x-R x*p x)^2/c x) = (fun x => (G x)^2/c x) := by
    ext x; ring
  refine ⟨fun x => G x+R x*p x, hGi.add hRp, heq.symm ▸ hGe, fun φ => ?_, ?_⟩
  · obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
    have hGtest := hGi.mul_bdd φ.property.1.continuous.aestronglyMeasurable (ae_of_all _ hC)
    have hsplit : (∫ x, p x*smoothShiftedTestDerivative v R φ x) =
        (∫ x, p x*smoothTestDerivative v φ x)+(∫ x, (R x*p x)*φ x) := by
      rw [← integral_add (smooth_test_derivative_integrable volume p hp v φ) (htest φ)]
      congr 1
      ext x
      change p x*(smoothTestDerivative v φ x+R x*φ x) = _
      ring
    have hh := hG φ
    rw [hsplit] at hh
    have hh' : (∫ x, G x*φ x) =
        -((∫ x, p x*smoothTestDerivative v φ x)+(∫ x, (R x*p x)*φ x)) := hh
    simp only [add_mul]
    rw [integral_add hGtest (htest φ), hh']
    ring
  · rw [heq]
    exact he

/-- Raccordement to the previously proved variational entropy limit. The
finite-energy hypothesis is derived from the approximating inequalities.
The conclusion contains a weak derivative, not an unidentified supremum. -/
theorem entropy_limit_with_weak_derivative
    (p c : (ℝ × ℝ) → ℝ) (hp : Integrable p volume)
    (hc : Integrable c volume) (hc0 : ∀ᵐ x ∂volume, 0 ≤ c x) (v : ℝ × ℝ)
    (En Gn Dn err : ℕ → ℝ) (E G γ : ℝ)
    (Qn : ℕ → smoothCompactTests → ℝ) (hγ : 0 < γ)
    (hE : Filter.Tendsto En Filter.atTop (nhds E))
    (hG : Filter.Tendsto Gn Filter.atTop (nhds G))
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hQ : ∀ φ, Filter.Tendsto (fun n => Qn n φ) Filter.atTop
      (nhds (-2*(∫ x, p x*smoothTestDerivative v φ x)-(∫ x, c x*(φ x)^2))))
    (hdual : ∀ n φ, Qn n φ ≤ Dn n)
    (hineq : ∀ n, En n+γ*Dn n ≤ Gn n+err n) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      Integrable (fun x => (D x)^2/c x) volume ∧
      (∀ φ : smoothCompactTests, (∫ x, D x*φ x) =
        -(∫ x, p x*smoothTestDerivative v φ x)) ∧
      E+γ*(∫ x, (D x)^2/c x) ≤ G := by
  let Q := fun φ : smoothCompactTests =>
    -2*(∫ x, p x*smoothTestDerivative v φ x)-(∫ x, c x*(φ x)^2)
  have hb : BddAbove (Set.range Q) := by
    refine ⟨(G-E)/γ, ?_⟩
    rintro _ ⟨φ,rfl⟩
    have hl := hE.add ((hQ φ).const_mul γ)
    have hr := hG.add herr
    have hh := le_of_tendsto_of_tendsto hl hr
      (Filter.Eventually.of_forall (fun n => le_trans
        (by have hm := mul_le_mul_of_nonneg_left (hdual n φ) hγ.le; linarith)
        (hineq n)))
    simp only [add_zero] at hh
    apply (le_div_iff₀ hγ).mpr
    linarith
  obtain ⟨D,hDi,hDe,hD,-,he⟩ := smooth_distributional_fisher_identification p c hp hc hc0 v hb
  refine ⟨D,hDi,hDe,hD,?_⟩
  rw [he]
  exact variational_entropy_limit En Gn Dn err E G γ Qn Q hγ hE hG herr hQ hdual hineq

/-- Algebraic identification with the book's centered price energy. The zero
 density case is included; no strictly positive limiting density is required. -/
theorem centered_price_quotient_energy (p a w f S m D : ℝ)
    (ha : 0 < a) (hw : 0 < w) (hD : D = p*(f+S)) :
    (D-(S+m)*p)^2/(p/(a*w)) = a*w*p*(f-m)^2 := by
  rw [hD]
  by_cases hp : p = 0
  · simp [hp]
  · field_simp
    <;> ring

/-- Corresponding factor energy, again valid on the zero-density set. -/
theorem factor_quotient_energy (p η g D : ℝ)
    (hη : 0 < η) (hD : D = p*g) :
    D^2/(p/η^2) = η^2*p*g^2 := by
  rw [hD]
  by_cases hp : p = 0
  · simp [hp]
  · field_simp
    <;> ring

/-- Strong L¹ convergence of the two coefficients is sufficient for every
actual smooth compact test. Bounded test derivatives are derived internally. -/
theorem smooth_fisher_dual_tendsto
    (pn cn : ℕ → (ℝ × ℝ) → ℝ) (p c : (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, Integrable (pn n) volume) (hcn : ∀ n, Integrable (cn n) volume)
    (hp : Integrable p volume) (hc : Integrable c volume)
    (hpc : Filter.Tendsto (fun n => ∫ x, |pn n x-p x|) Filter.atTop (nhds 0))
    (hcc : Filter.Tendsto (fun n => ∫ x, |cn n x-c x|) Filter.atTop (nhds 0))
    (v : ℝ × ℝ) (φ : smoothCompactTests) :
    Filter.Tendsto (fun n => -2*(∫ x, pn n x*smoothTestDerivative v φ x)-
      (∫ x, cn n x*(φ x)^2)) Filter.atTop
      (nhds (-2*(∫ x, p x*smoothTestDerivative v φ x)-(∫ x, c x*(φ x)^2))) := by
  have hs : ContDiff ℝ ∞ (smoothTestDerivative v φ) :=
    (φ.property.1.fderiv_right (by simp)).clm_apply contDiff_const
  have hk : HasCompactSupport (smoothTestDerivative v φ) := φ.property.2.fderiv_apply ℝ v
  obtain ⟨C,hC⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
  exact quadratic_dual_tendsto pn cn p c φ (smoothTestDerivative v φ)
    hpn hcn hp hc φ.property.1.continuous.aestronglyMeasurable hs.continuous.aestronglyMeasurable
    |C| |B| (abs_nonneg C) (abs_nonneg B)
    (ae_of_all _ (fun x => (hC x).trans (le_abs_self C)))
    (ae_of_all _ (fun x => (hB x).trans (le_abs_self B))) hpc hcc

/-- The limiting entropy inequality with its actual weak derivative, starting
from strong L¹ convergence of p_n,c_n rather than assumed dual convergence. -/
theorem entropy_L1_limit_with_weak_derivative
    (pn cn : ℕ → (ℝ × ℝ) → ℝ) (p c : (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, Integrable (pn n) volume) (hcn : ∀ n, Integrable (cn n) volume)
    (hp : Integrable p volume) (hc : Integrable c volume)
    (hc0 : ∀ᵐ x ∂volume, 0 ≤ c x)
    (hpc : Filter.Tendsto (fun n => ∫ x, |pn n x-p x|) Filter.atTop (nhds 0))
    (hcc : Filter.Tendsto (fun n => ∫ x, |cn n x-c x|) Filter.atTop (nhds 0))
    (v : ℝ × ℝ) (En Gn Dn err : ℕ → ℝ) (E G γ : ℝ) (hγ : 0 < γ)
    (hE : Filter.Tendsto En Filter.atTop (nhds E))
    (hG : Filter.Tendsto Gn Filter.atTop (nhds G))
    (herr : Filter.Tendsto err Filter.atTop (nhds 0))
    (hdual : ∀ n (φ : smoothCompactTests),
      -2*(∫ x, pn n x*smoothTestDerivative v φ x)-(∫ x, cn n x*(φ x)^2) ≤ Dn n)
    (hineq : ∀ n, En n+γ*Dn n ≤ Gn n+err n) :
    ∃ D : (ℝ × ℝ) → ℝ, Integrable D volume ∧
      Integrable (fun x => (D x)^2/c x) volume ∧
      (∀ φ : smoothCompactTests, (∫ x, D x*φ x) =
        -(∫ x, p x*smoothTestDerivative v φ x)) ∧
      E+γ*(∫ x, (D x)^2/c x) ≤ G := by
  exact entropy_limit_with_weak_derivative p c hp hc hc0 v En Gn Dn err E G γ
    (fun n φ => -2*(∫ x, pn n x*smoothTestDerivative v φ x)-(∫ x, cn n x*(φ x)^2))
    hγ hE hG herr
    (smooth_fisher_dual_tendsto pn cn p c hpn hcn hp hc hpc hcc v) hdual hineq

end
end LSV
