import LSV.EntropyVitali
import LSV.WeightedProducts
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace LSV
noncomputable section

/-- Positive entropy has an arbitrarily small density-moment cost, plus
mass. There is no additive constant integrated over the infinite domain. -/
theorem positive_entropy_growth (m ε : ℝ) (hm : 1 < m) (hε : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℝ, 0 ≤ z →
      max (z*Real.log z) 0 ≤ ε*z^m+K*z := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop (by linarith : 0 < m-1)).bound hε)
  let S := max R 1
  refine ⟨max (Real.log S) 0,le_max_right _ _,?_⟩
  intro z hz
  by_cases hsmall : z ≤ 1
  · have hn : z*Real.log z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz (Real.log_nonpos hz hsmall)
    rw [max_eq_right hn]
    exact add_nonneg (mul_nonneg (le_of_lt hε) (Real.rpow_nonneg hz _)) (mul_nonneg (le_max_right _ _) hz)
  · have hzp : 0 < z := by linarith
    have hlog : 0 ≤ Real.log z := Real.log_nonneg (le_of_lt (lt_of_not_ge hsmall))
    rw [max_eq_left (mul_nonneg hz hlog)]
    by_cases hlarge : S ≤ z
    · have hh := hR z ((le_max_left R 1).trans hlarge)
      simp only [Real.norm_eq_abs,abs_of_nonneg hlog,
        abs_of_nonneg (Real.rpow_nonneg hz (m-1))] at hh
      have hi := mul_le_mul_of_nonneg_right hh hz
      have hr : z^(m-1)*z = z^m := by
        rw [← Real.rpow_add_one (ne_of_gt hzp)]; congr 1; ring
      rw [mul_assoc,hr] at hi
      nlinarith [mul_nonneg (le_max_right (Real.log S) 0) hz]
    · have hzs : z ≤ S := le_of_lt (lt_of_not_ge hlarge)
      have hs : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      have hh := Real.strictMonoOn_log.monotoneOn hzp hs hzs
      have hi := mul_le_mul_of_nonneg_right (hh.trans (le_max_left (Real.log S) 0)) hz
      nlinarith [mul_nonneg (le_of_lt hε) (Real.rpow_nonneg hz m)]

/-- The negative entropy estimate used in the book, including z=0. -/
theorem negative_entropy_weight_bound (z W : ℝ) (hz : 0 ≤ z) (hW : 0 ≤ W) :
    max (-(z*Real.log z)) 0 ≤ W*z+Real.exp (-W-1) := by
  have href : 0 < Real.exp (-W-1) := Real.exp_pos _
  have hbase : -(z*Real.log z) ≤ W*z+Real.exp (-W-1) := by
    by_cases hzero : z = 0
    · simp only [hzero,zero_mul,mul_zero,neg_zero,zero_add]
      exact le_of_lt href
    · have hh := Real.self_sub_one_le_mul_log (div_nonneg hz (le_of_lt href))
      rw [Real.log_div hzero (ne_of_gt href),Real.log_exp] at hh
      have hi := mul_le_mul_of_nonneg_left hh (le_of_lt href)
      have he₁ : Real.exp (-W-1)*(z/Real.exp (-W-1)-1) = z-Real.exp (-W-1) := by field_simp
      have he₂ : Real.exp (-W-1)*(z/Real.exp (-W-1)*(Real.log z-(-W-1))) =
          z*(Real.log z+W+1) := by field_simp; ring
      rw [he₁,he₂] at hi
      nlinarith
  exact max_le hbase (add_nonneg (mul_nonneg hW hz) (le_of_lt href))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Markov bound for mass and weighted mass, using only the fourth-order
position moment encoded by W². No derivatives of zero extensions are used. -/
theorem position_entropy_tail_bounds (p W : Ω → ℝ) (R C : ℝ) (hR : 1 ≤ R)
    (hp : Integrable p μ) (hW : AEStronglyMeasurable W μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x) (hWone : ∀ᵐ x ∂μ, 1 ≤ W x)
    (hm : Integrable (fun x => (W x)^2*p x) μ)
    (hb : (∫ x, (W x)^2*p x ∂μ) ≤ C) :
    Integrable (fun x => W x*p x) μ ∧
    (∫ x in {x | R < W x}, W x*p x ∂μ) ≤ C/R ∧
    (∫ x in {x | R < W x}, p x ∂μ) ≤ C/R := by
  have hw : Integrable (fun x => W x*p x) μ := by
    apply hm.mono' (hW.mul hp.aestronglyMeasurable)
    filter_upwards [hpp,hWone] with x hx hy
    simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_nonneg hx,abs_of_nonneg (by linarith : 0 ≤ W x)]
    have ht : W x ≤ (W x)^2 := by nlinarith
    exact mul_le_mul_of_nonneg_right ht hx
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hset : NullMeasurableSet {x | R < W x} μ := nullMeasurableSet_lt aemeasurable_const hW.aemeasurable
  have hlocal : ∀ᵐ x ∂μ.restrict {x | R < W x}, R*(W x*p x) ≤ (W x)^2*p x := by
    filter_upwards [(hpp.filter_mono ae_restrict_le),(hWone.filter_mono ae_restrict_le),
      ae_restrict_mem₀ hset] with x hx hy hz
    have ht := mul_le_mul_of_nonneg_right (le_of_lt hz) (mul_nonneg (by linarith : 0 ≤ W x) hx)
    nlinarith
  have hi := integral_mono_ae (hw.restrict.const_mul R) hm.restrict hlocal
  rw [integral_const_mul] at hi
  have hglobal : (∫ x in {x | R < W x}, (W x)^2*p x ∂μ) ≤ C :=
    (setIntegral_le_integral hm (hpp.mono (fun x hx => mul_nonneg (sq_nonneg _) hx))).trans hb
  have htail : (∫ x in {x | R < W x}, W x*p x ∂μ) ≤ C/R :=
    (le_div_iff₀ hRp).mpr (by nlinarith)
  refine ⟨hw,htail,?_⟩
  apply le_trans _ htail
  apply integral_mono_ae hp.restrict hw.restrict
  filter_upwards [hpp.filter_mono ae_restrict_le,hWone.filter_mono ae_restrict_le] with x hx hy
  nlinarith

/-- Positive entropy tail estimate directly from the m-moment and mass tail. -/
theorem positive_entropy_tail (p W : Ω → ℝ) (R m ε K C D : ℝ)
    (hε : 0 ≤ ε) (hK : 0 ≤ K) (hp : Integrable p μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hm : Integrable (fun x => (p x)^m) μ) (hmb : (∫ x, (p x)^m ∂μ) ≤ C)
    (ht : (∫ x in {x | R < W x}, p x ∂μ) ≤ D)
    (hgrowth : ∀ z, 0 ≤ z → max (z*Real.log z) 0 ≤ ε*z^m+K*z) :
    Integrable (fun x => max (p x*Real.log (p x)) 0) μ ∧
    (∫ x in {x | R < W x}, max (p x*Real.log (p x)) 0 ∂μ) ≤ ε*C+K*D := by
  have hmeas : AEStronglyMeasurable (fun x => max (p x*Real.log (p x)) 0) μ :=
    (Real.continuous_mul_log.max continuous_const).comp_aestronglyMeasurable hp.aestronglyMeasurable
  have hi : Integrable (fun x => max (p x*Real.log (p x)) 0) μ := by
    apply ((hm.const_mul ε).add (hp.const_mul K)).mono' hmeas
    filter_upwards [hpp] with x hx
    simp only [Pi.add_apply,Real.norm_eq_abs,abs_of_nonneg (le_max_right (p x*Real.log (p x)) 0)]
    exact hgrowth _ hx
  refine ⟨hi,?_⟩
  have hterm : Integrable (fun x => ε*(p x)^m+K*p x) (μ.restrict {x | R < W x}) :=
    (hm.restrict.const_mul ε).add (hp.restrict.const_mul K)
  have hh := integral_mono_ae hi.restrict hterm (by
    filter_upwards [hpp.filter_mono ae_restrict_le] with x hx
    exact hgrowth _ hx)
  have h₁ : Integrable (fun x => ε*(p x)^m) (μ.restrict {x | R < W x}) := hm.restrict.const_mul ε
  rw [integral_add h₁ (hp.restrict.const_mul K),integral_const_mul,integral_const_mul] at hh
  have hpower : (∫ x in {x | R < W x}, (p x)^m ∂μ) ≤ C :=
    (setIntegral_le_integral hm (hpp.mono (fun x hx => Real.rpow_nonneg hx _))).trans hmb
  nlinarith [mul_le_mul_of_nonneg_left hpower hε,mul_le_mul_of_nonneg_left ht hK]


/-- Global integrability of all entropy parts from the book's m>1 density
moment, fourth-order position moment and fixed Gaussian reference. -/
theorem entropy_parts_integrable (p W : Ω → ℝ) (m : ℝ) (hmpos : 1 < m)
    (hp : Integrable p μ) (hW : AEStronglyMeasurable W μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x) (hWone : ∀ᵐ x ∂μ, 1 ≤ W x)
    (hm : Integrable (fun x => (p x)^m) μ)
    (hWm : Integrable (fun x => (W x)^2*p x) μ)
    (href : Integrable (fun x => Real.exp (-W x-1)) μ) :
    Integrable (fun x => max (p x*Real.log (p x)) 0) μ ∧
    Integrable (fun x => max (-(p x*Real.log (p x))) 0) μ ∧
    Integrable (fun x => p x*Real.log (p x)) μ := by
  have hiW := (position_entropy_tail_bounds p W 1 _ le_rfl hp hW hpp hWone hWm le_rfl).1
  obtain ⟨K,hK,hgrowth⟩ := positive_entropy_growth m 1 hmpos one_pos
  have hpositive := (positive_entropy_tail p W 1 m 1 K _ _ (by norm_num) hK hp hpp hm le_rfl
    (setIntegral_le_integral hp hpp) hgrowth).1
  have hnegative : Integrable (fun x => max (-(p x*Real.log (p x))) 0) μ := by
    apply (hiW.add href).mono'
      ((Real.continuous_mul_log.neg.max continuous_const).comp_aestronglyMeasurable hp.aestronglyMeasurable)
    filter_upwards [hpp,hWone] with x hx hy
    simp only [Pi.add_apply,Pi.neg_apply,Real.norm_eq_abs,abs_of_nonneg (le_max_right (-(p x*Real.log (p x))) 0)]
    exact negative_entropy_weight_bound _ _ hx (by linarith)
  refine ⟨hpositive,hnegative,?_⟩
  apply (hpositive.sub hnegative).congr
  filter_upwards [] with x
  simp only [Pi.sub_apply]
  by_cases hx : 0 ≤ p x*Real.log (p x)
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]; ring
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hx)),max_eq_left (by linarith : 0 ≤ -(p x*Real.log (p x)))]; ring

/-- Complete spatial entropy tail estimate. The constants only use the
m-density moment and fourth-order position moment; m may equal 7/4. -/
theorem absolute_entropy_tail (p W : Ω → ℝ) (R m ε K Cm Cw : ℝ)
    (hmpos : 1 < m) (hR : 1 ≤ R) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hp : Integrable p μ) (hW : AEStronglyMeasurable W μ)
    (hpp : ∀ᵐ x ∂μ, 0 ≤ p x) (hWone : ∀ᵐ x ∂μ, 1 ≤ W x)
    (hm : Integrable (fun x => (p x)^m) μ) (hmb : (∫ x, (p x)^m ∂μ) ≤ Cm)
    (hWm : Integrable (fun x => (W x)^2*p x) μ) (hWb : (∫ x, (W x)^2*p x ∂μ) ≤ Cw)
    (href : Integrable (fun x => Real.exp (-W x-1)) μ)
    (hgrowth : ∀ z, 0 ≤ z → max (z*Real.log z) 0 ≤ ε*z^m+K*z) :
    (∫ x in {x | R < W x}, |p x*Real.log (p x)| ∂μ) ≤
      ε*Cm+(K+1)*Cw/R+(∫ x in {x | R < W x}, Real.exp (-W x-1) ∂μ) := by
  have hpos := entropy_parts_integrable p W m hmpos hp hW hpp hWone hm hWm href
  have hposition := position_entropy_tail_bounds p W R Cw hR hp hW hpp hWone hWm hWb
  have hpostail := (positive_entropy_tail p W R m ε K Cm (Cw/R) hε hK hp hpp hm hmb hposition.2.2 hgrowth).2
  have hnegtail : (∫ x in {x | R < W x}, max (-(p x*Real.log (p x))) 0 ∂μ) ≤
      Cw/R+(∫ x in {x | R < W x}, Real.exp (-W x-1) ∂μ) := by
    have hsum : Integrable (fun x => W x*p x+Real.exp (-W x-1)) (μ.restrict {x | R < W x}) :=
      hposition.1.restrict.add href.restrict
    have hh := integral_mono_ae hpos.2.1.restrict hsum (by
      filter_upwards [hpp.filter_mono ae_restrict_le,hWone.filter_mono ae_restrict_le] with x hx hy
      exact negative_entropy_weight_bound _ _ hx (by linarith))
    rw [integral_add hposition.1.restrict href.restrict] at hh
    linarith [hposition.2.1]
  have he : (fun x => |p x*Real.log (p x)|) =
      (fun x => max (p x*Real.log (p x)) 0+max (-(p x*Real.log (p x))) 0) := by
    funext x
    by_cases hx : 0 ≤ p x*Real.log (p x)
    · rw [abs_of_nonneg hx,max_eq_left hx,max_eq_right (neg_nonpos.mpr hx)]; ring
    · have hx' : p x*Real.log (p x) ≤ 0 := le_of_lt (lt_of_not_ge hx)
      rw [abs_of_nonpos hx',max_eq_right hx',max_eq_left (neg_nonneg.mpr hx')]; ring
  rw [he,integral_add hpos.1.restrict hpos.2.1.restrict]
  have hcost : (K+1)*Cw/R = K*(Cw/R)+Cw/R := by ring
  rw [hcost]
  linarith

/-- The reference Gaussian in the book is integrable on the actual plane. -/
def spatialWeight (z : ℝ × ℝ) : ℝ := 1+z.1^2+z.2^2

theorem integrable_spatial_reference : Integrable (fun z : ℝ × ℝ => Real.exp (-spatialWeight z-1)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  have hh := (hg.mul_prod hg).const_mul (Real.exp (-2))
  convert hh using 1
  funext z
  dsimp [spatialWeight]
  rw [← Real.exp_add,← Real.exp_add]
  congr 1; ring

theorem integrable_time_spatial_reference {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] :
    Integrable (fun z : Z × (ℝ × ℝ) => Real.exp (-spatialWeight z.2-1)) (κ.prod volume) :=
  integrable_spatial_reference.comp_snd κ


theorem spatialWeight_one_le (z : ℝ × ℝ) : 1 ≤ spatialWeight z := by
  dsimp [spatialWeight]; nlinarith [sq_nonneg z.1,sq_nonneg z.2]

theorem spatialWeight_measurable : Measurable spatialWeight := by
  unfold spatialWeight
  fun_prop

/-- Finite volume of the coercive sublevels is proved for the book's actual
coordinate weight, so it need not be postulated as an extra condition. -/
theorem spatial_sublevel_finite (N : ℕ) :
    IsFiniteMeasure (volume.restrict {z : ℝ × ℝ | spatialWeight z ≤ (N:ℝ)+1}) := by
  let R : ℝ := (N:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hsubset : {z : ℝ × ℝ | spatialWeight z ≤ R} ⊆ Icc (-R) R ×ˢ Icc (-R) R := by
    intro z hz
    dsimp [spatialWeight] at hz
    have hx : z.1^2 ≤ R^2 := by nlinarith [sq_nonneg z.2]
    have hy : z.2^2 ≤ R^2 := by nlinarith [sq_nonneg z.1]
    exact ⟨abs_le.mp (abs_le_of_sq_le_sq hx (by linarith)),abs_le.mp (abs_le_of_sq_le_sq hy (by linarith))⟩
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubset) ((isCompact_Icc.prod isCompact_Icc).measure_lt_top))

/-- The same finite-sublevel property holds on any finite time interval. -/
theorem time_spatial_sublevel_finite {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] (N : ℕ) :
    IsFiniteMeasure ((κ.prod volume).restrict
      {z : Z × (ℝ × ℝ) | spatialWeight z.2 ≤ (N:ℝ)+1}) := by
  letI := spatial_sublevel_finite N
  have he : {z : Z × (ℝ × ℝ) | spatialWeight z.2 ≤ (N:ℝ)+1} =
      (Set.univ : Set Z) ×ˢ {z : ℝ × ℝ | spatialWeight z ≤ (N:ℝ)+1} := by ext z; simp
  rw [he,← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  infer_instance


def priceWeight (x : ℝ) : ℝ := 1+x^2

theorem priceWeight_one_le (x : ℝ) : 1 ≤ priceWeight x := by dsimp [priceWeight]; nlinarith [sq_nonneg x]
theorem priceWeight_measurable : Measurable priceWeight := by unfold priceWeight; fun_prop

theorem integrable_price_reference : Integrable (fun x : ℝ => Real.exp (-priceWeight x-1)) := by
  have hg : Integrable (fun x : ℝ => Real.exp (-x^2)) := by
    simpa only [neg_mul,one_mul] using integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1)
  convert hg.const_mul (Real.exp (-2)) using 1
  funext x
  dsimp [priceWeight]
  rw [← Real.exp_add]
  congr 1; ring

theorem price_sublevel_finite (N : ℕ) :
    IsFiniteMeasure (volume.restrict {x : ℝ | priceWeight x ≤ (N:ℝ)+1}) := by
  let R : ℝ := (N:ℝ)+1
  have hR : 1 ≤ R := by dsimp [R]; have hh : (0:ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hsubset : {x : ℝ | priceWeight x ≤ R} ⊆ Icc (-R) R := by
    intro x hx
    dsimp [priceWeight] at hx
    have hh : x^2 ≤ R^2 := by nlinarith
    exact abs_le.mp (abs_le_of_sq_le_sq hh (by linarith))
  apply isFiniteMeasure_restrict.mpr
  exact ne_of_lt (lt_of_le_of_lt (measure_mono hsubset) isCompact_Icc.measure_lt_top)

theorem time_price_sublevel_finite {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) [IsFiniteMeasure κ] (N : ℕ) :
    IsFiniteMeasure ((κ.prod volume).restrict {z : Z × ℝ | priceWeight z.2 ≤ (N:ℝ)+1}) := by
  letI := price_sublevel_finite N
  have he : {z : Z × ℝ | priceWeight z.2 ≤ (N:ℝ)+1} =
      (Set.univ : Set Z) ×ˢ {x : ℝ | priceWeight x ≤ (N:ℝ)+1} := by ext z; simp
  rw [he,← Measure.prod_restrict]
  simp only [Measure.restrict_univ]
  infer_instance

/-- The position moment W² is bounded by the fourth moments already proved
in the book; it is not a new growth assumption. -/
theorem spatialWeight_sq_le_fourth (z : ℝ × ℝ) :
    (spatialWeight z)^2 ≤ 3*(1+z.1^4+z.2^4) := by
  dsimp [spatialWeight]
  nlinarith [sq_nonneg (1-z.1^2),sq_nonneg (1-z.2^2),sq_nonneg (z.1^2-z.2^2)]

/-- Moment conversion for the actual time-space coordinate functions. -/
theorem position_moment_from_fourth {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) (p : Z × (ℝ × ℝ) → ℝ)
    (hp : Integrable p (κ.prod volume))
    (hpp : ∀ᵐ z ∂κ.prod volume, 0 ≤ p z)
    (hx : Integrable (fun z => z.2.1^4*p z) (κ.prod volume))
    (hy : Integrable (fun z => z.2.2^4*p z) (κ.prod volume)) :
    Integrable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) ∧
    (∫ z, (spatialWeight z.2)^2*p z ∂κ.prod volume) ≤
      3*((∫ z, p z ∂κ.prod volume)+(∫ z, z.2.1^4*p z ∂κ.prod volume)+(∫ z, z.2.2^4*p z ∂κ.prod volume)) := by
  have hsum : Integrable (fun z => p z+z.2.1^4*p z+z.2.2^4*p z) (κ.prod volume) := (hp.add hx).add hy
  have hmeas : AEStronglyMeasurable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) :=
    ((spatialWeight_measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable.mul hp.aestronglyMeasurable
  have hpoint : ∀ᵐ z ∂κ.prod volume,
      (spatialWeight z.2)^2*p z ≤ 3*(p z+z.2.1^4*p z+z.2.2^4*p z) := by
    filter_upwards [hpp] with z hz
    have hh := mul_le_mul_of_nonneg_right (spatialWeight_sq_le_fourth z.2) hz
    nlinarith
  have hi : Integrable (fun z => (spatialWeight z.2)^2*p z) (κ.prod volume) := by
    apply (hsum.const_mul 3).mono' hmeas
    filter_upwards [hpoint,hpp] with z hz hpz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hpz)] using hz
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hsum.const_mul 3) hpoint
  have h₁ : Integrable (fun z => p z+z.2.1^4*p z) (κ.prod volume) := hp.add hx
  rw [integral_const_mul,integral_add h₁ hy,integral_add hp hx] at hh
  exact hh


theorem priceWeight_sq_le_fourth (x : ℝ) : (priceWeight x)^2 ≤ 2*(1+x^4) := by
  dsimp [priceWeight]
  nlinarith [sq_nonneg (1-x^2)]

theorem price_position_moment_from_fourth {Z : Type*} [MeasurableSpace Z]
    (κ : Measure Z) (q : Z × ℝ → ℝ)
    (hq : Integrable q (κ.prod volume)) (hpp : ∀ᵐ z ∂κ.prod volume, 0 ≤ q z)
    (hx : Integrable (fun z => z.2^4*q z) (κ.prod volume)) :
    Integrable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) ∧
    (∫ z, (priceWeight z.2)^2*q z ∂κ.prod volume) ≤
      2*((∫ z, q z ∂κ.prod volume)+(∫ z, z.2^4*q z ∂κ.prod volume)) := by
  have hsum : Integrable (fun z => q z+z.2^4*q z) (κ.prod volume) := hq.add hx
  have hmeas : AEStronglyMeasurable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) :=
    ((priceWeight_measurable.comp measurable_snd).pow_const 2).aestronglyMeasurable.mul hq.aestronglyMeasurable
  have hpoint : ∀ᵐ z ∂κ.prod volume, (priceWeight z.2)^2*q z ≤ 2*(q z+z.2^4*q z) := by
    filter_upwards [hpp] with z hz
    have hh := mul_le_mul_of_nonneg_right (priceWeight_sq_le_fourth z.2) hz
    nlinarith
  have hi : Integrable (fun z => (priceWeight z.2)^2*q z) (κ.prod volume) := by
    apply (hsum.const_mul 2).mono' hmeas
    filter_upwards [hpoint,hpp] with z hz hpz
    simpa only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) hpz)] using hz
  refine ⟨hi,?_⟩
  have hh := integral_mono_ae hi (hsum.const_mul 2) hpoint
  rw [integral_const_mul,integral_add hq hx] at hh
  exact hh

end
end LSV
