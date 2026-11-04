import LSV.ScalarFrozenGaussianJetTime
import LSV.ScalarFrozenGaussianJointMeasurable
import LSV.ScalarACWeakTest

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem scalarFrozenJet_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (t y : ℝ) (i : Fin 3) : Measurable (scalarFrozenJet a t y i) := by
  have hA : Measurable (fun z : ℝ × ℝ=>scalarFrozenVariance a z.1 t y) :=
    scalarFrozenVariance_measurable_comp a ha _ _ _ measurable_fst measurable_const measurable_const
  change Measurable (fun z=>scalarFrozenJet a t y i z)
  fin_cases i <;> simp [scalarFrozenJet,scalarGaussianFirst,scalarGaussianSecond] <;> fun_prop

theorem scalarFrozenRate_measurable (a : ℝ × ℝ → ℝ) (ha : Measurable a)
    (t y : ℝ) (i : Fin 3) : Measurable (scalarFrozenRate a t y i) := by
  have hA : Measurable (fun z : ℝ × ℝ=>scalarFrozenVariance a z.1 t y) :=
    scalarFrozenVariance_measurable_comp a ha _ _ _ measurable_fst measurable_const measurable_const
  have hc : Measurable (fun z : ℝ × ℝ=>a (z.1,y)) :=
    ha.comp (measurable_fst.prodMk measurable_const)
  change Measurable (fun z=>scalarFrozenRate a t y i z)
  fin_cases i <;> simp [scalarFrozenRate,scalarGaussianFirst,scalarGaussianSecond,scalarGaussianThird,scalarGaussianFourth] <;>
    fun_prop

private theorem half_diff_bound (c u v A B : ℝ) (hc : |c|≤A) (hA : 0≤A)
    (hu : |u|≤B) (hv : |v|≤B) : |(-c)/2*(u-v)|≤A*B := by
  rw [abs_mul,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (A/2)*(B+B) := mul_le_mul
      (div_le_div_of_nonneg_right hc (by norm_num))
      ((abs_sub u v).trans (add_le_add hu hv)) (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- A common bound for the actual Gaussian test and its first two spatial
derivatives, and for the corresponding Borel time rates. -/
theorem scalarFrozenJet_rate_bound
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (R t y lo hi : ℝ)
    (hR : 0≤R) (hRt : R<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,lo≤a (s,y) ∧ a (s,y)≤hi) :
    ∃ C : ℝ,0≤C ∧ ∀ i : Fin 3,∀ s∈Icc 0 R,∀ x : ℝ,
      ‖scalarFrozenJet a t y i (s,x)‖≤C ∧ ‖scalarFrozenRate a t y i (s,x)‖≤C := by
  have ht : 0<t := hR.trans_lt hRt
  have hhi : 0≤hi := hlo.le.trans ((hb 0 ⟨le_rfl,ht.le⟩).1.trans (hb 0 ⟨le_rfl,ht.le⟩).2)
  obtain ⟨B,hB,hbound⟩ := scalarGaussian_jets_uniform_bound (lo*(t-R)) (hi*t)
    (mul_pos hlo (sub_pos.mpr hRt))
  refine ⟨(1+hi)*B,by positivity,?_⟩
  intro i s hs x
  have hst : s∈Icc 0 t := ⟨hs.1,hs.2.trans hRt.le⟩
  have hAb := scalarFrozenVariance_bounds a ha s t y lo hi hst.2
    (fun u hu=>hb u ⟨hs.1.trans hu.1,hu.2⟩)
  have hAm : scalarFrozenVariance a s t y∈Icc (lo*(t-R)) (hi*t) := by
    constructor
    · exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.2 t) hlo.le).trans hAb.1
    · exact hAb.2.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hhi)
  have hj := hbound _ hAm (y+scalarFrozenVariance a s t y/2) x
  have hc : |a (s,y)|≤hi := by rw [abs_of_nonneg (hlo.le.trans (hb s hst).1)]; exact (hb s hst).2
  have h01 := half_diff_bound (a (s,y)) _ _ hi B hc hhi hj.2.2.1 hj.2.1
  have h12 := half_diff_bound (a (s,y)) _ _ hi B hc hhi hj.2.2.2.1 hj.2.2.1
  have h23 := half_diff_bound (a (s,y)) _ _ hi B hc hhi hj.2.2.2.2 hj.2.2.2.1
  norm_num only [abs_mul,abs_div,abs_neg] at h01 h12 h23
  fin_cases i <;> simp [scalarFrozenJet,scalarFrozenRate,Real.norm_eq_abs] <;>
    constructor <;> nlinarith

set_option maxHeartbeats 800000 in
/-- The terminal-frozen Gaussian is a genuine admissible AC-time test of
the weak equation on every band [0,R] strictly before t. Its six Borel
functions, primitive identities and uniform bounds are all constructed. -/
def scalarFrozenACSpatialTest
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (R t y lo hi : ℝ)
    (hR : 0≤R) (hRt : R<t) (hlo : 0<lo)
    (hb : ∀ s∈Icc 0 t,lo≤a (s,y) ∧ a (s,y)≤hi) : ScalarACSpatialTest R := by
  classical
  let h := scalarFrozenJet_rate_bound a ha R t y lo hi hR hRt hlo hb
  let C := h.choose
  have hC : 0≤C := h.choose_spec.1
  have hbound := h.choose_spec.2
  have hpos (s : ℝ) (hs : s∈Icc 0 R) : 0<scalarFrozenVariance a s t y :=
    scalarFrozenVariance_pos a ha s t y lo hi (hs.2.trans_lt hRt) hlo
      (fun u hu=>hb u ⟨hs.1.trans hu.1,hu.2⟩)
  exact {
    jet := scalarFrozenJet a t y
    rate := scalarFrozenRate a t y
    jet_measurable := scalarFrozenJet_measurable a ha t y
    rate_measurable := scalarFrozenRate_measurable a ha t y
    C := C
    C_nonneg := hC
    bound := hbound
    jet_smooth := by
      intro s _
      simpa [scalarFrozenJet] using scalarGaussian_contDiff
        (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y)
    rate_smooth := by
      intro s _
      simpa [scalarFrozenRate] using scalarTerminalFrozenGaussian_rate_contDiff_source a s t y
    jet_deriv := by
      intro s hs
      funext x
      simpa [scalarFrozenJet] using (scalarGaussian_hasDerivAt
        (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x (hpos s hs)).deriv
    jet_deriv₂ := by
      intro s hs
      funext x
      simpa [scalarFrozenJet] using (scalarGaussianFirst_hasDerivAt
        (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x (hpos s hs)).deriv
    rate_deriv := by
      intro s hs
      funext x
      simpa [scalarFrozenRate] using (((scalarGaussianSecond_hasDerivAt
        (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x (hpos s hs)).sub
        (scalarGaussianFirst_hasDerivAt _ _ x (hpos s hs))).const_mul (-a (s,y)/2)).deriv
    rate_deriv₂ := by
      intro s hs
      funext x
      simpa [scalarFrozenRate] using (((scalarGaussianThird_hasDerivAt
        (y+scalarFrozenVariance a s t y/2) (scalarFrozenVariance a s t y) x (hpos s hs)).sub
        (scalarGaussianSecond_hasDerivAt _ _ x (hpos s hs))).const_mul (-a (s,y)/2)).deriv
    primitive := fun i s hs x=>scalarFrozenJet_primitive a ha 0 s t y lo hi hs.1
      (hs.2.trans_lt hRt) hlo hb i x
  }

end
end LSV
