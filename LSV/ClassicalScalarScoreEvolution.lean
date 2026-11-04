import LSV.ScalarConstructedClassicalDensity
import LSV.ScalarScoreTimeDerivative

open MeasureTheory Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section
namespace ClassicalPeriodicScalarDensity
variable {d : SmoothPeriodicScalarInput}

def score (g : ClassicalPeriodicScalarDensity d) (z : ℝ × ℝ) : ℝ := g.jet 1 z/g.jet 0 z
def timeJet (g : ClassicalPeriodicScalarDensity d) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  (scalarProductJet d.a g.jet (n+2) z+scalarProductJet d.a g.jet (n+1) z)/2
def scoreTime (g : ClassicalPeriodicScalarDensity d) (z : ℝ × ℝ) : ℝ :=
  (g.timeJet 1 z*g.jet 0 z-g.jet 1 z*g.timeJet 0 z)/(g.jet 0 z)^2
def scoreMoment (g : ClassicalPeriodicScalarDensity d) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Icc 0 d.L, g.jet 0 (t,x)*(g.score (t,x))^(2*n+2)
def scoreIntegrandRate (g : ClassicalPeriodicScalarDensity d) (n : ℕ) (z : ℝ × ℝ) : ℝ :=
  g.timeJet 0 z*(g.score z)^(2*n+2)+
    g.jet 0 z*(2*(n:ℝ)+2)*(g.score z)^(2*n+1)*g.scoreTime z

theorem score_slice (g : ClassicalPeriodicScalarDensity d) (t x : ℝ) :
    g.score (t,x)=scalarScore (fun y => g.jet 0 (t,y)) x := by
  rw [scalarScore,(g.spatial 0 t x).deriv]; rfl

theorem timeJet_continuous (g : ClassicalPeriodicScalarDensity d) (n : ℕ) :
    Continuous (g.timeJet n) :=
  ((scalarProductJet_continuous d.a d.smooth_a g.jet g.continuous (n+2)).add
    (scalarProductJet_continuous d.a d.smooth_a g.jet g.continuous (n+1))).div_const 2

theorem timeJet_spatial (g : ClassicalPeriodicScalarDensity d) (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun y => g.timeJet n (t,y)) (g.timeJet (n+1) (t,x)) x := by
  exact ((scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial (n+2) t x).add
    (scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial (n+1) t x)).div_const 2

theorem jet_hasDerivAt_time (g : ClassicalPeriodicScalarDensity d) (n : ℕ)
    (t x : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (fun s => g.jet n (s,x)) (g.timeJet n (t,x)) t :=
  (g.time_equation n t ⟨ht.1.le,ht.2.le⟩ x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem timeJet_zero_divergence (g : ClassicalPeriodicScalarDensity d)
    (t : ℝ) (ht : t∈Icc 0 d.T) :
    (fun x => g.timeJet 0 (t,x))=
      deriv (fun x => g.jet 0 (t,x)*scalarScoreVelocity (fun y => d.a (t,y)) (fun y => g.jet 0 (t,y)) x) := by
  rw [← scalarScoreVelocity_forward (fun y => d.a (t,y)) (fun y => g.jet 0 (t,y))
    (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)) (g.smooth_space 0 t) (g.positive t ht)]
  funext x
  have hp : deriv (fun y => d.a (t,y)*g.jet 0 (t,y))=
      (fun y => scalarProductJet d.a g.jet 1 (t,y)) :=
    funext (fun y => (scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial 0 t y).deriv)
  unfold scalarForward
  rw [hp]
  exact (((scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial 1 t x).add
    (scalarProductJet_hasDerivAt d.a d.smooth_a g.jet g.spatial 0 t x)).div_const 2).deriv.symm

/-- Differentiation of the score moments for the CONSTRUCTED regularity.
Global smoothness outside the closed time cylinder is not required. -/
theorem scoreMoment_hasDerivAt (g : ClassicalPeriodicScalarDensity d) (n : ℕ)
    (t : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (g.scoreMoment n)
      (∫ x in Icc 0 d.L, scalarScoreSpatialRate (fun y => g.jet 0 (t,y))
        (scalarScoreVelocity (fun y => d.a (t,y)) (fun y => g.jet 0 (t,y))) n x) t := by
  have hp (z : ℝ × ℝ) (hz : z∈Icc 0 d.T ×ˢ Icc 0 d.L) : g.jet 0 z≠0 :=
    (g.positive z.1 hz.1 z.2).ne'
  have hs : ContinuousOn g.score (Icc 0 d.T ×ˢ Icc 0 d.L) :=
    (g.continuous 1).continuousOn.div (g.continuous 0).continuousOn hp
  have hst : ContinuousOn g.scoreTime (Icc 0 d.T ×ˢ Icc 0 d.L) :=
    (((g.timeJet_continuous 1).continuousOn.mul (g.continuous 0).continuousOn).sub
      ((g.continuous 1).continuousOn.mul (g.timeJet_continuous 0).continuousOn)).div
      ((g.continuous 0).continuousOn.pow 2) (fun z hz => pow_ne_zero _ (hp z hz))
  have hd : HasDerivAt (g.scoreMoment n) (∫ x in Icc 0 d.L, g.scoreIntegrandRate n (t,x)) t := by
    have hsub : Icc (t/2) ((t+d.T)/2)⊆Icc 0 d.T := by
      intro s hs; constructor <;> linarith [ht.1,ht.2,hs.1,hs.2]
    have hprod := Set.prod_mono hsub (Subset.rfl : Icc (0:ℝ) d.L⊆Icc 0 d.L)
    apply hasDerivAt_integral_Icc_local
      (fun s x => g.jet 0 (s,x)*(g.score (s,x))^(2*n+2))
      (fun s x => g.scoreIntegrandRate n (s,x)) 0 d.L (t/2) ((t+d.T)/2) t (by linarith [ht.1]) (by linarith [ht.2])
    · exact ((g.continuous 0).continuousOn.mul (hs.pow _)).mono hprod
    · exact (((g.timeJet_continuous 0).continuousOn.mul (hs.pow _)).add
        ((((g.continuous 0).continuousOn.mul continuousOn_const).mul (hs.pow _)).mul hst)).mono hprod
    · intro s hsm x _
      have hi : s∈Ioo 0 d.T := by constructor <;> linarith [hsm.1,hsm.2,ht.1,ht.2]
      have hq := g.jet_hasDerivAt_time 0 s x hi
      have hscore : HasDerivAt (fun u => g.score (u,x)) (g.scoreTime (s,x)) s := by
        simpa only [score,scoreTime,Pi.div_apply] using!
          (g.jet_hasDerivAt_time 1 s x hi).div hq (g.positive s (hsub hsm) x).ne'
      convert hq.mul (hscore.pow (2*n+2)) using 1
      simp only [scoreIntegrandRate,Pi.pow_apply,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        show 2*n+2-1=2*n+1 by omega]
      ring
  convert hd using 1
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  let q := fun y => g.jet 0 (t,y)
  let F := scalarScoreVelocity (fun y => d.a (t,y)) q
  have hq := g.smooth_space 0 t
  have hpos := g.positive t ⟨ht.1.le,ht.2.le⟩
  have hF := scalarScoreVelocity_smooth (fun y => d.a (t,y)) q
    (d.smooth_a.comp (contDiff_const.prodMk contDiff_id)) hq hpos
  have he₀ := g.timeJet_zero_divergence t ⟨ht.1.le,ht.2.le⟩
  have he₁ : g.timeJet 1 (t,x)=deriv (deriv (fun y => q y*F y)) x := by
    rw [← (g.timeJet_spatial 0 t x).deriv,he₀]
  have heS : g.scoreTime (t,x)=deriv (deriv F) x+deriv (scalarScore q) x*F x+
      scalarScore q x*deriv F x := by
    unfold scoreTime
    rw [he₁,congrFun he₀ x,← (g.spatial 0 t x).deriv]
    exact scalarScore_divergence_variation q F hq hF hpos x
  simp only [scoreIntegrandRate,scalarScoreSpatialRate,heS,congrFun he₀ x,g.score_slice]
  rfl

end ClassicalPeriodicScalarDensity
end
end LSV
