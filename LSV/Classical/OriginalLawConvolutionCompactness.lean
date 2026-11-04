import LSV.Classical.CompactLawConvolution
import LSV.Classical.OriginalCenteredMomentTimeBound
import LSV.Classical.OriginalPeriodicEntropyFamily
import LSV.SmoothCompactTestBounds

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

/-- The localized convolution of the ONE family selected before the
positive-time windows, compact sets, and smoothing parameters. -/
def periodicEntropyFamilyLawConvolution (d : OriginalLSVCoefficientValues)
    (hT : 0<d.T) (lam : ℝ) (hlam : 0≤lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (χ : ℝ×ℝ→ℝ) (m n : ℕ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  let F:=d.periodicEntropyFamily hT lam hlam μ₀
  localizedLawConvolution χ (lsvKernel m)
    ((F.systems n).centeredLaw (d.classicalScalarCurve_profile hT n lam hlam μ₀)
      (F.limit n) w.1) w.2

/-- Actual law convolutions are uniformly bounded and jointly
equicontinuous after a finite prefix. Their temporal modulus follows from
the nonlinear equation; no continuity of the centred laws is assumed. -/
theorem periodicEntropyFamily_lawConvolution_equicontinuous
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (m : ℕ) :
    ∃ N : ℕ,∃ B : ℝ,0≤B ∧
      (∀ n t z,|d.periodicEntropyFamilyLawConvolution hT lam hlam.le μ₀ χ m n (t,z)|≤B) ∧
      Equicontinuous (fun n : {n : ℕ // N≤n}=>fun w : (Icc (0:ℝ) d.T)×(ℝ×ℝ)=>
        d.periodicEntropyFamilyLawConvolution hT lam hlam.le μ₀ χ m n (w.1,w.2)) := by
  obtain ⟨Bχ,hBχ,hbχ,Aχ,hAχ⟩:=smooth_compact_spatial_bounded_lipschitz χ hχ hcχ
  obtain ⟨BK,hBK,hbK,AK,hAK⟩:=smooth_compact_spatial_bounded_lipschitz (lsvKernel m)
    (lsvKernel_smooth m) (lsvKernel_compact m)
  obtain ⟨R,_,hR,_,hzx,hzy,_⟩:=smooth_compact_test_generator_bounds χ hχ hcχ
  obtain ⟨N,hN⟩:=exists_nat_gt R
  have hrad (n : ℕ) (hn : N≤n) : R<driftTorusRadius n := by
    have hh : (N:ℝ)≤n:=by exact_mod_cast hn
    dsimp [driftTorusRadius]
    have hnn : (0:ℝ)≤n:=Nat.cast_nonneg n
    linarith
  obtain ⟨C,hC,hbudget⟩:=d.classical_actual_uniform_centered_moment_time_bound hT lam hlam μ₀ hi₀
  let F:=d.periodicEntropyFamily hT lam hlam.le μ₀
  refine ⟨N,Bχ*BK,mul_nonneg hBχ hBK,?_,?_⟩
  · intro n t z
    exact localizedLawConvolution_abs_le χ (lsvKernel m) Bχ BK hBχ hbχ hbK _ z
  apply equicontinuous_of_time_spatial_bounds 0 d.T _ (Bχ*AK) (by positivity)
  · intro n t z w
    exact localizedLawConvolution_spatial_bound χ (lsvKernel m) hχ.continuous.measurable
      (lsvKernel_smooth m).continuous.measurable Bχ BK hBχ hbχ hbK AK hAK _ z w
  · intro z
    let φ : ℝ×ℝ→ℝ:=fun y=>χ y*lsvKernel m (z-y)
    have hφ : ContDiff ℝ ∞ φ:=hχ.mul ((lsvKernel_smooth m).comp (contDiff_const.sub contDiff_id))
    have hcφ : HasCompactSupport φ:=hcχ.mul_right
    obtain ⟨_,M,_,hM,_,_,hTest⟩:=smooth_compact_test_generator_bounds φ hφ hcφ
    refine ⟨M*C,mul_nonneg hM hC,?_⟩
    intro n s t
    exact hbudget R n (hrad n n.property) (F.systems n) (F.limit n) φ hφ
      (fun y hy=>by dsimp only [φ]; rw [hzx y hy,zero_mul])
      (fun y hy=>by dsimp only [φ]; rw [hzy y hy,zero_mul])
      M hM hTest t t.property s s.property

/-- Arzelà–Ascoli is applied to the actual law convolutions on a closed
cylinder. Only a finite initial set of tori is excluded. -/
theorem periodicEntropyFamily_lawConvolution_compact
    (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (lam : ℝ) (hlam : 0<lam) (μ₀ : ProbabilityMeasure (ℝ×ℝ))
    (hi₀ : Integrable (fun z : ℝ×ℝ=>Real.exp (2*lam*z.2^2)) (μ₀ : Measure (ℝ×ℝ)))
    (χ : ℝ×ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (m : ℕ) (R : ℝ) :
    ∃ N : ℕ,∃ G : {n : ℕ // N≤n}→((Icc (0:ℝ) d.T)×(Metric.closedBall (0:ℝ×ℝ) R))→ᵇℝ,
      (∀ n w,G n w=d.periodicEntropyFamilyLawConvolution hT lam hlam.le μ₀ χ m n (w.1,w.2)) ∧
      IsCompact (closure (range G)) := by
  obtain ⟨N,B,_,hb,he⟩:=d.periodicEntropyFamily_lawConvolution_equicontinuous
    hT lam hlam μ₀ hi₀ χ hχ hcχ m
  let Z:=(Icc (0:ℝ) d.T)×(Metric.closedBall (0:ℝ×ℝ) R)
  let f : {n : ℕ // N≤n}→Z→ℝ:=fun n w=>
    d.periodicEntropyFamilyLawConvolution hT lam hlam.le μ₀ χ m n (w.1,w.2)
  have he' : Equicontinuous f := by
    intro z
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩:=Metric.equicontinuousAt_iff.mp (he (z.1,(z.2:ℝ×ℝ))) ε hε
    refine ⟨δ,hδ,?_⟩
    intro w hw n
    apply hd (w.1,(w.2:ℝ×ℝ)) _ n
    simpa only [Z,Prod.dist_eq,Subtype.dist_eq] using hw
  let G : {n : ℕ // N≤n}→Z→ᵇℝ:=fun n=>
    BoundedContinuousFunction.mkOfCompact ⟨f n,he'.continuous n⟩
  refine ⟨N,G,fun _ _=>rfl,?_⟩
  exact bounded_equicontinuous_family_compact_closure G B
    (fun n w=>hb n w.1 w.2) he'

end OriginalLSVCoefficientValues
end
end LSV
