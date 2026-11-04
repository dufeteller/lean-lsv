import LSV.WeakIdentityTestClosure

open MeasureTheory Set
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Leibniz rule for a scalar parameter and the actual unnormalised rectangle.
Only joint continuity of the integrand and its parameter derivative is used;
the spatial integration variables need not be differentiable. -/
theorem hasDerivAt_rectIntegral_parameter (Lx Ly : ℝ)
    (F G : ℝ × (ℝ × ℝ) → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hd : ∀ t z, HasDerivAt (fun s => F (s,z)) (G (t,z)) t) (t : ℝ) :
    HasDerivAt (fun s => rectIntegral Lx Ly (fun x y => F (s,(x,y))))
      (rectIntegral Lx Ly (fun x y => G (t,(x,y)))) t := by
  have hcF : Continuous (fun w : (ℝ × ℝ) × ℝ => F (w.1.1,(w.1.2,w.2))) :=
    hF.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hcG : Continuous (fun w : (ℝ × ℝ) × ℝ => G (w.1.1,(w.1.2,w.2))) :=
    hG.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))
  have hinnerF : Continuous (fun w : ℝ × ℝ => ∫ y in Icc 0 Ly, F (w.1,(w.2,y))) :=
    continuous_parametric_integral_of_continuous hcF isCompact_Icc
  have hinnerG : Continuous (fun w : ℝ × ℝ => ∫ y in Icc 0 Ly, G (w.1,(w.2,y))) :=
    continuous_parametric_integral_of_continuous hcG isCompact_Icc
  apply hasDerivAt_integral_Icc
    (fun s x => ∫ y in Icc 0 Ly, F (s,(x,y)))
    (fun s x => ∫ y in Icc 0 Ly, G (s,(x,y))) 0 Lx t hinnerF hinnerG
  intro s x
  apply hasDerivAt_integral_Icc (fun r y => F (r,(x,y))) (fun r y => G (r,(x,y))) 0 Ly s
  · exact hF.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · exact hG.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  · intro r y
    exact hd r (x,y)
end
end LSV
