import LSV.LocalKilledKernelDefectComparison
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
variable {X : Type*} [MeasurableSpace X]

/-- A genuine positive-part estimate for finite measures. Only a splitting
of the input measure is used, not a comparison with the target measure. -/
theorem positive_measure_defect_split
    (μ μ₁ μ₂ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure μ₁]
    [IsFiniteMeasure ν] (hμ : μ≤μ₁+μ₂) :
    μ-ν≤(μ₁-ν)+μ₂ := by
  apply Measure.sub_le_iff_le_add.mpr
  have h₁ : μ₁≤(μ₁-ν)+ν:=Measure.sub_le_iff_le_add.mp le_rfl
  calc
    μ≤μ₁+μ₂:=hμ
    _≤((μ₁-ν)+ν)+μ₂:=add_le_add h₁ le_rfl
    _=((μ₁-ν)+μ₂)+ν:=by ac_rfl

/-- The destination-restricted positive discrepancy of two true densities
is bounded by their local L1 discrepancy. No regularity of these densities
or weak Taylor estimate is used. -/
theorem destination_positive_defect_le_density_L1
    (μ ν m : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (u g : X→ℝ) (hu : Measurable u) (hg : Measurable g)
    (hg0 : ∀ᵐx∂m,0≤g x)
    (hμ : μ=m.withDensity (fun x=>ENNReal.ofReal (u x)))
    (hν : ν=m.withDensity (fun x=>ENNReal.ofReal (g x)))
    (D : Set X) (hD : MeasurableSet D) (hi : IntegrableOn (fun x=>u x-g x) D m) :
    (μ.restrict D-ν) univ≤ENNReal.ofReal (∫x in D,|u x-g x|∂m) := by
  have hμD : μ.restrict D=m.withDensity (D.indicator (fun x=>ENNReal.ofReal (u x))) := by
    rw [hμ,restrict_withDensity hD,withDensity_indicator hD]
  rw [positive_measure_defect_density_mass (μ.restrict D) ν m
    (D.indicator (fun x=>ENNReal.ofReal (u x))) (fun x=>ENNReal.ofReal (g x))
    (hu.ennreal_ofReal.indicator hD) hg.ennreal_ofReal hμD hν]
  calc
    _≤∫⁻x,D.indicator (fun x=>ENNReal.ofReal |u x-g x|) x∂m:=by
      apply lintegral_mono_ae
      filter_upwards [hg0] with x hx
      by_cases hxd : x∈D
      · simp only [Set.indicator_of_mem hxd]
        rw [←ENNReal.ofReal_sub _ hx]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      · simp [Set.indicator_of_notMem hxd]
    _=∫⁻x in D,ENNReal.ofReal |u x-g x|∂m:=lintegral_indicator hD _
    _=ENNReal.ofReal (∫x in D,|u x-g x|∂m):=
      (ofReal_integral_eq_lintegral_ofReal hi.abs (ae_of_all _ (fun x=>abs_nonneg _))).symm

/-- Split the actual destination defect into a near-field L1 residual and
the mass entering from the far-field part of the reference. The kernel
and its transported near-field density are the actual measures. -/
theorem kernel_destination_defect_split_L1
    (κ : Kernel X X) [IsFiniteKernel κ]
    (q qnear qfar ν m : Measure X) [IsFiniteMeasure q]
    [IsFiniteMeasure qnear] [IsFiniteMeasure qfar] [IsFiniteMeasure ν]
    (hq : q=qnear+qfar)
    (u g : X→ℝ) (hu : Measurable u) (hg : Measurable g)
    (hg0 : ∀ᵐx∂m,0≤g x)
    (huκ : κ∘ₘqnear=m.withDensity (fun x=>ENNReal.ofReal (u x)))
    (hν : ν=m.withDensity (fun x=>ENNReal.ofReal (g x)))
    (D : Set X) (hD : MeasurableSet D) (hi : IntegrableOn (fun x=>u x-g x) D m) :
    ((κ∘ₘq).restrict D-ν) univ≤
      ENNReal.ofReal (∫x in D,|u x-g x|∂m)+(κ∘ₘqfar) D := by
  have hs : (κ∘ₘq).restrict D=
      (κ∘ₘqnear).restrict D+(κ∘ₘqfar).restrict D:=by
    rw [hq,Measure.comp_add,Measure.restrict_add]
  have hb:=positive_measure_defect_split ((κ∘ₘq).restrict D)
    ((κ∘ₘqnear).restrict D) ((κ∘ₘqfar).restrict D) ν hs.le
  calc
    _≤(((κ∘ₘqnear).restrict D-ν)+(κ∘ₘqfar).restrict D) univ:=hb univ
    _=((κ∘ₘqnear).restrict D-ν) univ+(κ∘ₘqfar) D:=by
      simp only [Measure.add_apply,Measure.restrict_apply_univ]
    _≤_:=add_le_add
      (destination_positive_defect_le_density_L1 (κ∘ₘqnear) ν m u g hu hg hg0 huκ hν D hD hi)
      le_rfl


/-- A cutoff is used at the source, so no sharp boundary is introduced
in the near-field density. The far-field measure is proved to be dominated
by the reference law restricted to the exterior set E. -/
theorem kernel_destination_defect_cutoff_L1
    (κ : Kernel X X) [IsFiniteKernel κ]
    (q ν m : Measure X) [IsFiniteMeasure q] [IsFiniteMeasure ν]
    (χ : X→ℝ) (hχ : Measurable χ) (hχb : ∀x,0≤χ x ∧ χ x≤1)
    (E : Set X) (hE : MeasurableSet E) (hχone : ∀x∉E,χ x=1)
    (u g : X→ℝ) (hu : Measurable u) (hg : Measurable g)
    (hg0 : ∀ᵐx∂m,0≤g x)
    (huκ : κ∘ₘq.withDensity (fun x=>ENNReal.ofReal (χ x))=
      m.withDensity (fun x=>ENNReal.ofReal (u x)))
    (hν : ν=m.withDensity (fun x=>ENNReal.ofReal (g x)))
    (D : Set X) (hD : MeasurableSet D) (hi : IntegrableOn (fun x=>u x-g x) D m) :
    ((κ∘ₘq).restrict D-ν) univ≤
      ENNReal.ofReal (∫x in D,|u x-g x|∂m)+(κ∘ₘq.restrict E) D := by
  let qnear:=q.withDensity (fun x=>ENNReal.ofReal (χ x))
  let qfar:=q.withDensity (fun x=>ENNReal.ofReal (1-χ x))
  have hnear : qnear≤q:=by
    calc
      _≤q.withDensity (fun _=>1):=withDensity_mono (ae_of_all _ (fun x=>by
        simpa using ENNReal.ofReal_le_ofReal (hχb x).2))
      _=q:=withDensity_one
  have hfar : qfar≤q.restrict E:=by
    rw [←withDensity_indicator_one hE]
    apply withDensity_mono
    apply ae_of_all
    intro x
    by_cases hx : x∈E
    · simp only [Set.indicator_of_mem hx,Pi.one_apply]
      exact (ENNReal.ofReal_le_ofReal (show 1-χ x≤1 by linarith [(hχb x).1])).trans_eq
        ENNReal.ofReal_one
    · simp [Set.indicator_of_notMem hx,hχone x hx]
  letI : IsFiniteMeasure qnear:=isFiniteMeasure_of_le q hnear
  letI : IsFiniteMeasure qfar:=isFiniteMeasure_of_le (q.restrict E) hfar
  have hsplit : q=qnear+qfar:=by
    dsimp [qnear,qfar]
    rw [←withDensity_add_left hχ.ennreal_ofReal]
    have he : (fun x=>ENNReal.ofReal (χ x))+(fun x=>ENNReal.ofReal (1-χ x))=
        (fun _=>1) := by
      funext x
      rw [Pi.add_apply,←ENNReal.ofReal_add (hχb x).1 (sub_nonneg.mpr (hχb x).2)]
      simp
    rw [he]
    change q=q.withDensity (1 : X→ℝ≥0∞)
    exact withDensity_one.symm
  exact (kernel_destination_defect_split_L1 κ q qnear qfar ν m hsplit u g hu hg hg0
    huκ hν D hD hi).trans (add_le_add le_rfl ((kernel_comp_mono_measure κ hfar) D))

/-- A strong temporal primitive splits the density error into the actual
adjoint-step remainder and the error from freezing the density in time.
Neither remainder is assumed small by this identity. -/
theorem density_L1_error_split_primitive
    (m : Measure X) (D : Set X) (u g p A G : X→ℝ)
    (hu : IntegrableOn u D m) (hg : IntegrableOn g D m)
    (hp : IntegrableOn p D m) (hA : IntegrableOn A D m) (hG : IntegrableOn G D m)
    (hprimitive : ∀ᵐx∂m.restrict D,g x=p x+G x) :
    (∫x in D,|u x-g x|∂m)≤
      (∫x in D,|u x-p x-A x|∂m)+(∫x in D,|A x-G x|∂m) := by
  have hi₁ : IntegrableOn (fun x=>|u x-p x-A x|) D m := by
    simpa only [IntegrableOn,Pi.sub_apply] using (hu.sub hp |>.sub hA |>.abs)
  have hi₂ : IntegrableOn (fun x=>|A x-G x|) D m := by
    simpa only [IntegrableOn,Pi.sub_apply] using (hA.sub hG |>.abs)
  calc
    _≤∫x in D,(|u x-p x-A x|+|A x-G x|)∂m := by
      apply integral_mono_ae (hu.sub hg |>.abs) (hi₁.add hi₂)
      filter_upwards [hprimitive] with x hx
      calc
        |u x-g x|=|(u x-p x-A x)+(A x-G x)|:=by rw [hx]; congr 1; ring
        _≤_:=abs_add_le _ _
    _=_:=integral_add hi₁ hi₂

end
end LSV
