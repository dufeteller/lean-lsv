import LSV.FourierKernelTestApproximation

open MeasureTheory Set
open scoped BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

theorem partialX_test_add (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    partialX (fun z => F z+G z) = fun z => partialX F z+partialX G z := by
  funext z
  exact (smooth_slice_derivative_x _ (hF.add hG) z.1 z.2).unique
    ((smooth_slice_derivative_x F hF z.1 z.2).add (smooth_slice_derivative_x G hG z.1 z.2))

theorem partialY_test_add (F G : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    partialY (fun z => F z+G z) = fun z => partialY F z+partialY G z := by
  funext z
  exact (smooth_slice_derivative_y _ (hF.add hG) z.1 z.2).unique
    ((smooth_slice_derivative_y F hF z.1 z.2).add (smooth_slice_derivative_y G hG z.1 z.2))

theorem partialX_test_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    partialX (fun z => c*F z) = fun z => c*partialX F z := by
  funext z
  exact (smooth_slice_derivative_x _ (contDiff_const.mul hF) z.1 z.2).unique
    ((smooth_slice_derivative_x F hF z.1 z.2).const_mul c)

theorem partialY_test_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (hF : ContDiff ℝ ∞ F) :
    partialY (fun z => c*F z) = fun z => c*partialY F z := by
  funext z
  exact (smooth_slice_derivative_y _ (contDiff_const.mul hF) z.1 z.2).unique
    ((smooth_slice_derivative_y F hF z.1 z.2).const_mul c)

theorem generatorTestWeights_test_add (β : ℝ → ℝ) (F G : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (i : Fin 4) (w : ℝ × (ℝ × ℝ)) :
    generatorTestWeights β (fun z => F z+G z) i w =
      generatorTestWeights β F i w+generatorTestWeights β G i w := by
  have hx := partialX_test_add F G hF hG
  have hy := partialY_test_add F G hF hG
  have hxx : partialX (partialX (fun z => F z+G z)) =
      fun z => partialX (partialX F) z+partialX (partialX G) z := by
    rw [hx,partialX_test_add _ _ (smooth_partialX _ hF) (smooth_partialX _ hG)]
  have hxy : partialY (partialX (fun z => F z+G z)) =
      fun z => partialY (partialX F) z+partialY (partialX G) z := by
    rw [hx,partialY_test_add _ _ (smooth_partialX _ hF) (smooth_partialX _ hG)]
  have hyy : partialY (partialY (fun z => F z+G z)) =
      fun z => partialY (partialY F) z+partialY (partialY G) z := by
    rw [hy,partialY_test_add _ _ (smooth_partialY _ hF) (smooth_partialY _ hG)]
  fin_cases i <;> simp [generatorTestWeights] <;>
    (try simp only [hxx,hxy,hyy]) <;> (try simp only [hx,hy]) <;> ring

theorem generatorTestWeights_test_const_mul (β : ℝ → ℝ) (c : ℝ) (F : ℝ × ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (i : Fin 4) (w : ℝ × (ℝ × ℝ)) :
    generatorTestWeights β (fun z => c*F z) i w = c*generatorTestWeights β F i w := by
  have hx := partialX_test_const_mul c F hF
  have hy := partialY_test_const_mul c F hF
  have hxx : partialX (partialX (fun z => c*F z)) = fun z => c*partialX (partialX F) z := by
    rw [hx,partialX_test_const_mul c _ (smooth_partialX _ hF)]
  have hxy : partialY (partialX (fun z => c*F z)) = fun z => c*partialY (partialX F) z := by
    rw [hx,partialY_test_const_mul c _ (smooth_partialX _ hF)]
  have hyy : partialY (partialY (fun z => c*F z)) = fun z => c*partialY (partialY F) z := by
    rw [hy,partialY_test_const_mul c _ (smooth_partialY _ hF)]
  fin_cases i <;> simp [generatorTestWeights] <;>
    (try simp only [hxx,hxy,hyy]) <;> (try simp only [hx,hy]) <;> ring
end
end LSV
