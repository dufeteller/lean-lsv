import LSV.WeakGeneratorMomentBound
import LSV.Classical.ActualMomentEvolution

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Bounds on precisely the spatial derivatives occurring in the LSV
generator, in physical coordinates. No bound on the value of the test is
needed for the generator estimate. -/
def LSVGeneratorTestBound (φ : ℝ × ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ z, |partialX φ z|≤M ∧ |partialX (partialX φ) z|≤M ∧
    |partialY (partialX φ) z|≤M ∧ |partialY (partialY φ) z|≤M ∧
    |partialY φ z|≤M

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- A timewise estimate for the actual generator. It uses moments under
the actual law, rather than a supremum of its factor drift. -/
theorem actual_generator_moment_bound (hg : g.SmoothFactorTimeProfile)
    (L : S.StrongDensityLimit) (t : ℝ) (ht : t∈Icc 0 g.T)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (M aMax etaMax bMoment : ℝ)
    (hM : 0≤M) (hEtaMax : 0≤etaMax)
    (hEta : ∀ y, 0≤g.timeEta (t,y) ∧ g.timeEta (t,y)≤etaMax)
    (ha : Integrable (fun z => S.torusEffectiveVariance L (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))
    (hb : Integrable (fun z => S.torusFactorDrift (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))
    (haMoment : (∫ z, S.torusEffectiveVariance L (t,z)
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤aMax)
    (hbMoment : (∫ z, |S.torusFactorDrift (t,z)|
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤bMoment)
    (hTest : LSVGeneratorTestBound φ M) :
    Integrable (fun z => S.torusGenerator L φ (t,z))
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) ∧
    (∫ z, |S.torusGenerator L φ (t,z)|
      ∂(S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))))≤
      M*((1+etaMax/2)*aMax+etaMax/2+etaMax^2/2+bMoment) := by
  let R := torusRectangleRepresentative g.initial.Lx g.initial.Ly
  let aw := fun z => S.torusEffectiveVariance L (t,z)
  let rho := fun z => g.timeRho (t,R z)
  let eta := fun z => g.timeEta (t,(R z).2)
  let b := fun z => S.torusFactorDrift (t,z)
  let u := fun z => (partialX (partialX φ) (R z)-partialX φ (R z))/2
  let v := fun z => partialY (partialX φ) (R z)
  let w := fun z => partialY (partialY φ) (R z)/2
  let zf := fun z => partialY φ (R z)
  let G := fun z => u z*aw z+v z*(rho z*eta z*Real.sqrt (aw z))+
    w z*(eta z)^2+zf z*b z
  have hG : G=fun z => S.torusGenerator L φ (t,z) := by
    funext z
    dsimp only [G,u,v,w,zf,aw,rho,eta,b,R,torusGenerator,quotientBorelField,
      rectangularGenerator,rectangularMixedCovariance,torusEffectiveVariance,
      torusFactorDrift,ClassicalPeriodicScalarCurve.timeFactorDiffusion]
    ring
  have hmeas : AEStronglyMeasurable G
      (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2))) := by
    rw [hG]
    exact ((S.torusGenerator_measurable hg L φ hφ).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  have hcoeff : ∀ z, 0≤aw z ∧ 0≤eta z ∧ eta z≤etaMax ∧ |rho z|≤1 := by
    intro z
    exact ⟨(S.torusEffectiveVariance_positive L (t,z)).le,
      (hEta _).1,(hEta _).2,(g.correlation t ht (R z)).trans g.rhoStar_lt_one.le⟩
  have htest : ∀ z, |u z|≤M ∧ |v z|≤M ∧ |w z|≤M/2 ∧ |zf z|≤M := by
    intro z
    obtain ⟨hx,hxx,hxy,hyy,hy⟩ := hTest (R z)
    refine ⟨?_,hxy,?_,hy⟩
    · dsimp only [u]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hh := abs_sub (partialX (partialX φ) (R z)) (partialX φ (R z))
      linarith
    · dsimp only [w]
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right hyy (by norm_num)
  have hh := weak_generator_moment_bound
    (S.torusLawReal hg L t : Measure (UnitAddTorus (Fin 2)))
    aw rho eta b u v w zf M aMax etaMax bMoment hM hEtaMax ha hb haMoment hbMoment
    hmeas (Filter.Eventually.of_forall hcoeff) (Filter.Eventually.of_forall htest)
  change Integrable G _ ∧ (∫ z, |G z| ∂_)≤_ at hh
  simpa only [hG] using hh

end ClassicalSelectedFiniteDensitySequence
end
end LSV
