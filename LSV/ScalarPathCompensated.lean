import LSV.ScalarPathGeneratorAction
import LSV.ContinuousLawMomentConvergence

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section

theorem fourth_add_bound (x y : ℝ) : (x+y)^4≤8*(x^4+y^4) := by
  have he := (show Even (4:ℕ) from by decide).add_pow_le (a:=x) (b:=y)
  norm_num at he
  exact he

theorem lintegral_fourth_add_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (C D : ℝ) (hC : 0≤C) (hD : 0≤D)
    (hX4 : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C)
    (hY4 : (∫⁻ z,ENNReal.ofReal ((Y z)^4) ∂μ)≤ENNReal.ofReal D) :
    (∫⁻ z,ENNReal.ofReal ((X z+Y z)^4) ∂μ)≤ENNReal.ofReal (8*(C+D)) := by
  calc (∫⁻ z,ENNReal.ofReal ((X z+Y z)^4) ∂μ)
      ≤∫⁻ z,ENNReal.ofReal (8*((X z)^4+(Y z)^4)) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (fourth_add_bound _ _))
    _ = 8*((∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)+(∫⁻ z,ENNReal.ofReal ((Y z)^4) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),
        ENNReal.ofReal_add (by positivity : 0≤(X _ )^4) (by positivity : 0≤(Y _ )^4)]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop)]
      norm_num
    _ ≤8*(ENNReal.ofReal C+ENNReal.ofReal D) := mul_le_mul' le_rfl (add_le_add hX4 hY4)
    _ = _ := by rw [← ENNReal.ofReal_add hC hD,ENNReal.ofReal_mul (by norm_num)]; norm_num

theorem lintegral_sq_bound_of_fourth {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (C : ℝ) (hC : 0≤C)
    (hX4 : (∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ z,ENNReal.ofReal ((X z)^2) ∂μ)≤ENNReal.ofReal (1+C) := by
  calc (∫⁻ z,ENNReal.ofReal ((X z)^2) ∂μ)
      ≤∫⁻ z,ENNReal.ofReal (1+(X z)^4) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg ((X z)^2-1)]))
    _ = 1+(∫⁻ z,ENNReal.ofReal ((X z)^4) ∂μ) := by
      simp_rw [ENNReal.ofReal_add (by norm_num : (0:ℝ)≤1) (by positivity : 0≤(X _)^4)]
      rw [lintegral_add_left (by fun_prop)]
      simp
    _ ≤1+ENNReal.ofReal C := add_le_add le_rfl hX4
    _ = _ := by rw [ENNReal.ofReal_add (by norm_num) hC]; norm_num

theorem lintegral_sq_weighted_sub_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y F : Ω → ℝ) (hX : Measurable X) (hY : Measurable Y)
    (B C D : ℝ) (hC : 0≤C) (hD : 0≤D) (hF : ∀ z,|F z|≤B)
    (hX2 : (∫⁻ z,ENNReal.ofReal ((X z)^2) ∂μ)≤ENNReal.ofReal C)
    (hY2 : (∫⁻ z,ENNReal.ofReal ((Y z)^2) ∂μ)≤ENNReal.ofReal D) :
    (∫⁻ z,ENNReal.ofReal ((F z*(X z-Y z))^2) ∂μ)≤ENNReal.ofReal (2*B^2*(C+D)) := by
  have he (z : Ω) : (F z*(X z-Y z))^2≤2*B^2*((X z)^2+(Y z)^2) := by
    have hb : (F z)^2≤B^2 := by
      have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hF z))).mpr (hF z)
      simpa only [sq_abs] using hsq
    have hb' : (X z-Y z)^2≤2*((X z)^2+(Y z)^2) := by nlinarith [sq_nonneg (X z+Y z)]
    rw [mul_pow]
    calc (F z)^2*(X z-Y z)^2≤B^2*(2*((X z)^2+(Y z)^2)) :=
          mul_le_mul hb hb' (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  calc (∫⁻ z,ENNReal.ofReal ((F z*(X z-Y z))^2) ∂μ)
      ≤∫⁻ z,ENNReal.ofReal (2*B^2*((X z)^2+(Y z)^2)) ∂μ :=
        lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal (2*B^2)*
        ((∫⁻ z,ENNReal.ofReal ((X z)^2) ∂μ)+(∫⁻ z,ENNReal.ofReal ((Y z)^2) ∂μ)) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤2*B^2),
        ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      rw [lintegral_const_mul _ (by fun_prop),lintegral_add_left (by fun_prop)]
    _ ≤ENNReal.ofReal (2*B^2)*(ENNReal.ofReal C+ENNReal.ofReal D) :=
      mul_le_mul' le_rfl (add_le_add hX2 hY2)
    _ = _ := by rw [← ENNReal.ofReal_add hC hD,← ENNReal.ofReal_mul (by positivity : 0≤2*B^2)]

namespace OriginalLSVCoefficientValues

def scalarPathBracket (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  2*scalarPathAction (extendedFactorDiffusion d.T d.amin d.a) (fun _=>1) d.T hT t.1 z

def scalarPathCompensated (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  z t-z ⟨0,⟨le_rfl,hT⟩⟩+d.scalarPathBracket hT t z/2

def scalarPathSquareCompensated (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) : ℝ :=
  (d.scalarPathCompensated hT t z)^2-d.scalarPathBracket hT t z

theorem scalarPathBracket_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (t : Icc (0:ℝ) d.T) (z : C(Icc (0:ℝ) d.T,ℝ)) :
    |d.scalarPathBracket hT t z|≤d.T*d.amax := by
  have haB : ∀ sx,|extendedFactorDiffusion d.T d.amin d.a sx|≤d.amax := by
    intro sx
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have hb := scalarPathAction_bound _ (fun _=>1) d.amax 1 haB (by simp) d.T hT t t.2.1 z
  dsimp [scalarPathBracket]
  rw [abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2), mul_one] at hb ⊢
  have hA : 0≤d.amax := d.amin_pos.le.trans d.amin_le_amax
  nlinarith [mul_le_mul_of_nonneg_right t.2.2 hA]

/-- The canonical compensated process has a common fourth-moment bound
under any path law carrying the already proved increment estimate. -/
theorem scalarPathCompensated_fourth_bound (d : OriginalLSVCoefficientValues) (hT : 0≤d.T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) d.T,ℝ)) (t : Icc (0:ℝ) d.T)
    (hAcont : Continuous (d.scalarPathBracket hT t))
    (C : ℝ) (hC : 0≤C)
    (hm : (∫⁻ z,ENNReal.ofReal ((z t-z ⟨0,⟨le_rfl,hT⟩⟩)^4)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤ENNReal.ofReal C) :
    (∫⁻ z,ENNReal.ofReal ((d.scalarPathCompensated hT t z)^4)
      ∂(P:Measure C(Icc (0:ℝ) d.T,ℝ)))≤
        ENNReal.ofReal (8*(C+(d.T*d.amax/2)^4)) := by
  apply lintegral_fourth_add_bound _ _ _ (by fun_prop)
    (hAcont.measurable.div_const 2) C ((d.T*d.amax/2)^4) hC (by positivity) hm
  apply (lintegral_mono (g:=fun _=>ENNReal.ofReal ((d.T*d.amax/2)^4)) _).trans_eq (by simp)
  intro z
  apply ENNReal.ofReal_le_ofReal
  have hb : |d.scalarPathBracket hT t z/2|≤d.T*d.amax/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (d.scalarPathBracket_bound hT t z) (by norm_num)
  have hp := pow_le_pow_left₀ (abs_nonneg _) hb 4
  convert hp using 1
  calc (d.scalarPathBracket hT t z/2)^4=((d.scalarPathBracket hT t z/2)^2)^2 := by ring
    _ = (|d.scalarPathBracket hT t z/2|^2)^2 := by rw [sq_abs]
    _ = _ := by ring

end OriginalLSVCoefficientValues
end
end LSV
