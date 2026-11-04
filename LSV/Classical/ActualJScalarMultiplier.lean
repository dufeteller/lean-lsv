import LSV.ActualJScalarMultiplier
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ScalarSourceSampling

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalPeriodicScalarCurve

def scalarJMultiplier (g : ClassicalPeriodicScalarCurve) (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  finiteCellStep (g.tau (n+1)) (fun i : Fin (n+1) =>
    g.q (g.time (n+1) i.succ,tx.2)*g.priceSourceField (n+1) (Nat.succ_pos n) i tx.2) tx.1

def limitScalarJMultiplier (g : ClassicalPeriodicScalarCurve) (tx : ℝ × ℝ) : ℝ :=
  (scalarProductJet g.a g.density.jet 1 tx+g.a tx*g.q tx)^2/(g.a tx*g.q tx)

/-- The true averaged scalar combination cancels the endpoint score. This
uses differentiation of the actual product a_i q_i, not an assumed derivative
limit for the quotient a_i. -/
theorem price_source_field_flux_average (g : ClassicalPeriodicScalarCurve)
    (N : ℕ) (hN : 0<N) (i : Fin N) (x : ℝ) :
    g.q (g.time N i.succ,x)*g.priceSourceField N hN i x =
      (timeAverage (g.time N i.castSucc) (g.time N i.succ)
        (scalarProductJet g.a g.density.jet 1) x+
       timeAverage (g.time N i.castSucc) (g.time N i.succ) (fun w => g.a w*g.q w) x)^2 /
      timeAverage (g.time N i.castSucc) (g.time N i.succ) (fun w => g.a w*g.q w) x := by
  let l := g.time N i.castSucc
  let r := g.time N i.succ
  let A := (g.averagedCoeff N hN i).a
  let Q := fun x => g.q (r,x)
  let F := fun w => g.a w*g.q w
  have hprod : (fun x => A x*Q x)=timeAverage l r F :=
    averagedPrice_flux l r g.a g.q (g.positive_q r (g.time_mem N hN i.succ))
  have hd := smooth_product_first_derivative A Q (timeAverage l r F)
    (g.averagedCoeff N hN i).sa (g.smooth_q_slice r)
    ((g.density.averagedFlux_smooth l r).div_const (r-l)) hprod x
  have hD : deriv Q x=g.qx (r,x) := (g.q_slice_derivative r x).deriv
  have hUd : deriv (timeAverage l r F) x =
      timeAverage l r (scalarProductJet g.a g.density.jet 1) x :=
    ((timeSliceIntegral_jet_derivative l r (scalarProductJet g.a g.density.jet)
      g.density.fluxJet_continuous g.density.fluxJet_spatial 0 x).div_const (r-l)).deriv
  rw [hUd,hD] at hd
  have hv := congrFun hprod x
  change A x*Q x=timeAverage l r F x at hv
  have hq : Q x≠0 := ne_of_gt (g.positive_q r (g.time_mem N hN i.succ) x)
  have ha : A x≠0 := ne_of_gt ((g.averagedCoeff N hN i).pa x)
  change Q x*((deriv A x+A x+A x*(g.qx (r,x)/Q x))^2/A x)=_
  rw [← hd,← hv]
  field_simp
  <;> ring

theorem scalarJMultiplier_measurable (g : ClassicalPeriodicScalarCurve) (n : ℕ) :
    Measurable (g.scalarJMultiplier n) := by
  have hm := finiteCellStep_parameter_measurable (g.tau (n+1))
    (fun i : Fin (n+1) => fun z : ℝ × ℝ =>
      g.q (g.time (n+1) i.succ,z.1)*g.priceSourceField (n+1) (Nat.succ_pos n) i z.1)
    (fun i => by
      apply Continuous.measurable
      unfold priceSourceField endpointScore
      have hder := (contDiff_infty_iff_deriv.mp (g.averagedCoeff (n+1) (Nat.succ_pos n) i).sa).2.continuous
      have hq : Continuous (fun z : ℝ × ℝ => g.q (g.time (n+1) i.succ,z.1)) :=
        g.continuous_q.comp (continuous_const.prodMk continuous_fst)
      have hqy : Continuous (fun z : ℝ × ℝ => g.qx (g.time (n+1) i.succ,z.1)) :=
        g.continuous_qx.comp (continuous_const.prodMk continuous_fst)
      have hq0 (z : ℝ × ℝ) : g.q (g.time (n+1) i.succ,z.1)≠0 :=
        ne_of_gt (g.positive_q _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ) _)
      have hA : Continuous (fun z : ℝ × ℝ => (g.averagedCoeff (n+1) (Nat.succ_pos n) i).a z.1) :=
        (g.averagedCoeff (n+1) (Nat.succ_pos n) i).sa.continuous.comp continuous_fst
      exact hq.mul ((((hder.comp continuous_fst).add hA).add (hA.mul (hqy.div hq hq0))).pow 2 |>.div hA
        (fun z => ne_of_gt ((g.averagedCoeff (n+1) (Nat.succ_pos n) i).pa z.1))))
  exact hm.comp (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const (a:=(0:ℝ)))))

theorem scalarJMultiplier_bounds_tendsto (g : ClassicalPeriodicScalarCurve) :
    ∃ C : ℝ, 0≤C ∧
      (∀ n, ∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx, |g.scalarJMultiplier n tx|≤C) ∧
      (∀ᵐ tx ∂activePriceMeasure g.T g.initial.Lx,
        Tendsto (fun n => g.scalarJMultiplier n tx) atTop (𝓝 (g.limitScalarJMultiplier tx))) := by
  obtain ⟨_,Q,_,hQ,hqb⟩ := positive_periodic_cylinder_bounds g.T g.initial.Lx g.initial.hLx
    g.q g.continuous_q g.positive_q g.periodic_q
  obtain ⟨B,hB,hBb⟩ := g.price_source_field_uniform_bound
  let F := fun w => g.a w*g.q w
  have hFt := g.averagedScalarField_ae_tendsto F (g.smooth_a.continuous.mul g.continuous_q)
  have hDt := g.averagedScalarField_ae_tendsto (scalarProductJet g.a g.density.jet 1)
    (g.density.fluxJet_continuous 1)
  have ht : ∀ᵐ tx : ℝ × ℝ ∂activePriceMeasure g.T g.initial.Lx,
      tx.1 ∈ Ioc 0 g.T := Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  refine ⟨Q*B,mul_nonneg hQ.le hB,?_,?_⟩
  · intro n
    filter_upwards [ht] with tx htt
    have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
      rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
    obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ htime
    rw [scalarJMultiplier,finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
    have hqs := g.positive_q _ (g.time_mem (n+1) (Nat.succ_pos n) i.succ) tx.2
    have hps : 0 ≤ g.priceSourceField (n+1) (Nat.succ_pos n) i tx.2 :=
      div_nonneg (sq_nonneg _) ((g.averagedCoeff _ _ i).pa _).le
    rw [abs_of_nonneg (mul_nonneg hqs.le hps)]
    exact mul_le_mul (hqb _ (g.time_mem _ (Nat.succ_pos n) i.succ) _).2
      (hBb (n+1) (Nat.succ_pos n) i tx.2) hps hQ.le
  · filter_upwards [ht,hFt,hDt] with tx htt hf hd
    have he (n : ℕ) : g.scalarJMultiplier n tx =
        (g.averagedScalarField n (scalarProductJet g.a g.density.jet 1) tx+g.averagedScalarField n F tx)^2/
          g.averagedScalarField n F tx := by
      have htime : tx.1 ∈ Ioc 0 (((n+1:ℕ):ℝ)*g.tau (n+1)) := by
        rwa [g.total_grid_time (n+1) (Nat.succ_pos n)]
      obtain ⟨i,hi⟩ := gridTimeCell_cover _ _ htime
      unfold scalarJMultiplier averagedScalarField
      simp_rw [finiteCellStep_on_cell _ (g.tau_positive _ (Nat.succ_pos n)) _ i _ hi]
      exact g.price_source_field_flux_average (n+1) (Nat.succ_pos n) i tx.2
    have hpos : F tx≠0 := ne_of_gt (mul_pos (g.positive_a _ _) (g.positive_q _ ⟨htt.1.le,htt.2⟩ _))
    convert ((hd.add hf).pow 2).div hf hpos using 1
    · funext n; exact he n
    · rfl

/-- The limiting multiplier is exactly q(a_x+a+aS)^2/a from the book. -/
theorem limitScalarJMultiplier_book_formula (g : ClassicalPeriodicScalarCurve) (tx : ℝ × ℝ)
    (ht : tx.1 ∈ Icc 0 g.T) :
    g.limitScalarJMultiplier tx = g.q tx *
      (partialY g.a tx+g.a tx+g.a tx*(g.qx tx/g.q tx))^2/g.a tx := by
  unfold limitScalarJMultiplier
  simp only [scalarProductJet,Nat.zero_add,Nat.reduceAdd]
  change (partialY g.a tx*g.q tx+g.a tx*g.qx tx+g.a tx*g.q tx)^2/
    (g.a tx*g.q tx)=_
  field_simp [ne_of_gt (g.positive_q _ ht _),ne_of_gt (g.positive_a _ _)]
  <;> ring
end ClassicalPeriodicScalarCurve
end
end LSV
