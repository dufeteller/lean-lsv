import LSV.ScalarFrozenTimePrimitive
import LSV.ScalarGaussianJetVariance

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- The three actual source-coordinate jets of the terminal-frozen kernel. -/
def scalarFrozenJet (a : ℝ × ℝ → ℝ) (t y : ℝ) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  let A := scalarFrozenVariance a z.1 t y
  ![gaussianPDFReal (y+A/2) A.toNNReal z.2,
    scalarGaussianFirst (y+A/2) A z.2,
    scalarGaussianSecond (y+A/2) A z.2] i

/-- Their Borel time rates. These are actual Gaussian derivatives, and
are not derivatives of the coefficient a. -/
def scalarFrozenRate (a : ℝ × ℝ → ℝ) (t y : ℝ) (i : Fin 3) (z : ℝ × ℝ) : ℝ :=
  let A := scalarFrozenVariance a z.1 t y;
  -a (z.1,y)/2 *
    (![scalarGaussianSecond (y+A/2) A z.2-scalarGaussianFirst (y+A/2) A z.2,
      scalarGaussianThird (y+A/2) A z.2-scalarGaussianSecond (y+A/2) A z.2,
      scalarGaussianFourth (y+A/2) A z.2-scalarGaussianThird (y+A/2) A z.2] i)

/-- Transfer the proved AC composition identity to a function agreeing
with it on positive variances. All variance and chain-rule assumptions are
explicitly verified for the three Gaussian jets below. -/
theorem scalarFrozenVariance_primitive_congr
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r b t y lo hi : ℝ)
    (hrb : r≤b) (hbt : b<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi)
    (F G R : ℝ → ℝ) (hF : ContDiffOn ℝ 1 F (Ioi 0))
    (hFG : ∀ A,0<A → F A=G A)
    (hD : ∀ A,0<A → HasDerivAt F (R A/2) A) :
    G (scalarFrozenVariance a b t y)=G (scalarFrozenVariance a r t y)+
      ∫ s in r..b,(-a (s,y)/2)*R (scalarFrozenVariance a s t y) := by
  have hpos : ∀ s∈Icc r b,0<scalarFrozenVariance a s t y := by
    intro s hs
    exact scalarFrozenVariance_pos a ha s t y lo hi (hs.2.trans_lt hbt) hlo
      (fun u hu => hb u ⟨hs.1.trans hu.1,hu.2⟩)
  have hp := scalarFrozenVariance_contDiff_comp_primitive a ha r b t y lo hi
    hrb hbt hlo hb F hF
  rw [hFG _ (hpos b ⟨hrb,le_rfl⟩),hFG _ (hpos r ⟨le_rfl,hrb⟩)] at hp
  convert hp using 2
  apply intervalIntegral.integral_congr_ae_restrict
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
  rw [uIoc_of_le hrb] at hs
  rw [(hD _ (hpos s ⟨hs.1.le,hs.2⟩)).deriv]
  ring

/-- Actual primitive identities for all three spatial jets on a band
strictly before the terminal time. Time measurability of a is sufficient. -/
theorem scalarFrozenJet_primitive
    (a : ℝ × ℝ → ℝ) (ha : Measurable a) (r b t y lo hi : ℝ)
    (hrb : r≤b) (hbt : b<t) (hlo : 0<lo)
    (hb : ∀ u∈Icc r t,lo≤a (u,y) ∧ a (u,y)≤hi) (i : Fin 3) (x : ℝ) :
    scalarFrozenJet a t y i (b,x)=scalarFrozenJet a t y i (r,x)+
      ∫ s in r..b,scalarFrozenRate a t y i (s,x) := by
  fin_cases i
  · have hD : ∀ A : ℝ,0<A → HasDerivAt (fun u=>scalarBackwardGaussian u x y)
        ((scalarGaussianSecond (y+A/2) A x-scalarGaussianFirst (y+A/2) A x)/2) A := by
      intro A hA
      have hh := scalarBackwardGaussian_hasDerivAt_variance A x y hA
      rwa [scalarBackwardGaussian_variance_generator A x y hA] at hh
    have hp := scalarFrozenVariance_primitive_congr a ha r b t y lo hi hrb hbt hlo hb
      (fun A=>scalarBackwardGaussian A x y)
      (fun A=>gaussianPDFReal (y+A/2) A.toNNReal x)
      (fun A=>scalarGaussianSecond (y+A/2) A x-scalarGaussianFirst (y+A/2) A x)
      ((scalarBackwardGaussian_contDiffOn_variance x y).of_le (by simp))
      (fun A hA=>scalarBackwardGaussian_eq_pdf A x y hA.le) hD
    simpa [scalarFrozenJet,scalarFrozenRate] using hp
  · have hp := scalarFrozenVariance_primitive_congr a ha r b t y lo hi hrb hbt hlo hb
      (fun A=>scalarBackwardGaussianFirst A x y)
      (fun A=>scalarGaussianFirst (y+A/2) A x)
      (fun A=>scalarGaussianThird (y+A/2) A x-scalarGaussianSecond (y+A/2) A x)
      ((scalarBackwardGaussianFirst_contDiffOn_variance x y).of_le (by simp))
      (fun A hA=>scalarBackwardGaussianFirst_eq A x y hA.le)
      (fun A hA=>scalarBackwardGaussianFirst_hasDerivAt_variance A x y hA)
    simpa [scalarFrozenJet,scalarFrozenRate] using hp
  · have hp := scalarFrozenVariance_primitive_congr a ha r b t y lo hi hrb hbt hlo hb
      (fun A=>scalarBackwardGaussianSecond A x y)
      (fun A=>scalarGaussianSecond (y+A/2) A x)
      (fun A=>scalarGaussianFourth (y+A/2) A x-scalarGaussianThird (y+A/2) A x)
      ((scalarBackwardGaussianSecond_contDiffOn_variance x y).of_le (by simp))
      (fun A hA=>scalarBackwardGaussianSecond_eq A x y hA.le)
      (fun A hA=>scalarBackwardGaussianSecond_hasDerivAt_variance A x y hA)
    simpa [scalarFrozenJet,scalarFrozenRate] using hp

end
end LSV
