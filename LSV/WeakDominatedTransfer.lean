import LSV.WeakScalarComposition

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace LSV
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Dominated convergence with a bounded test; the majorant concerns fields,
not assumed convergence of any distributional identity. -/
theorem dominated_test_tendsto
    (fn : ℕ → Ω → ℝ) (f H φ : Ω → ℝ)
    (hfn : ∀ n, AEStronglyMeasurable (fn n) μ) (hH : Integrable H μ)
    (hb : ∀ n, ∀ᵐ z ∂μ, |fn n z| ≤ H z)
    (ht : ∀ᵐ z ∂μ, Tendsto (fun n => fn n z) atTop (𝓝 (f z)))
    (hφ : AEStronglyMeasurable φ μ) (C : ℝ) (hC : 0 ≤ C)
    (hφb : ∀ᵐ z ∂μ, |φ z| ≤ C) :
    Tendsto (fun n => ∫ z, fn n z*φ z ∂μ) atTop (𝓝 (∫ z, f z*φ z ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun z => C*H z)
    (fun n => (hfn n).mul hφ) (hH.const_mul C)
  · intro n
    filter_upwards [hb n,hφb] with z hz hφz
    simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
    exact (mul_le_mul_of_nonneg_left hφz (abs_nonneg _)).trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hz hC)
  · exact ht.mono (fun z hz => hz.mul_const (φ z))

/-- Pass actual weak identities to dominated limits. This is used only after
the identities for the auxiliary scalar cutoffs have been proved. -/
theorem weak_identity_dominated_limit
    (pn Dn : ℕ → (ℝ × ℝ) → ℝ) (p D H K : (ℝ × ℝ) → ℝ)
    (hpn : ∀ n, AEStronglyMeasurable (pn n) volume)
    (hDn : ∀ n, AEStronglyMeasurable (Dn n) volume)
    (hH : Integrable H volume) (hK : Integrable K volume)
    (hpb : ∀ n, ∀ᵐ z ∂volume, |pn n z| ≤ H z)
    (hDb : ∀ n, ∀ᵐ z ∂volume, |Dn n z| ≤ K z)
    (hpt : ∀ᵐ z ∂volume, Tendsto (fun n => pn n z) atTop (𝓝 (p z)))
    (hDt : ∀ᵐ z ∂volume, Tendsto (fun n => Dn n z) atTop (𝓝 (D z)))
    (v : ℝ × ℝ)
    (hw : ∀ n, ∀ φ : smoothCompactTests, (∫ z, Dn n z*φ z) = -(∫ z, pn n z*smoothTestDerivative v φ z)) :
    ∀ φ : smoothCompactTests, (∫ z, D z*φ z) = -(∫ z, p z*smoothTestDerivative v φ z) := by
  intro φ
  obtain ⟨B,hB⟩ := φ.property.2.exists_bound_of_continuous φ.property.1.continuous
  have hdc : Continuous (smoothTestDerivative v φ) :=
    ((φ.property.1.fderiv_right (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply contDiff_const).continuous
  obtain ⟨A,hA⟩ := (φ.property.2.fderiv_apply ℝ v).exists_bound_of_continuous hdc
  have h1 := dominated_test_tendsto Dn D K φ hDn hK hDb hDt
    φ.property.1.continuous.aestronglyMeasurable |B| (abs_nonneg _)
    (ae_of_all _ (fun z => (hB z).trans (le_abs_self _)))
  have h2 := (dominated_test_tendsto pn p H (smoothTestDerivative v φ) hpn hH hpb hpt
    hdc.aestronglyMeasurable |A| (abs_nonneg _)
    (ae_of_all _ (fun z => (hA z).trans (le_abs_self _)))).neg
  rw [show (fun n => ∫ z, Dn n z*φ z) = (fun n => -(∫ z, pn n z*smoothTestDerivative v φ z)) from funext (fun n => hw n φ)] at h1
  exact tendsto_nhds_unique h1 h2
end
end LSV
