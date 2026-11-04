import LSV.Classical.WholeSpaceGaussianW21Continuity
import LSV.FiniteWeightedL1Bound
import LSV.EulerFrozenOperatorError

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

def timeGaussianJetFreeze (ε : ℝ) (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ)
    (r : ℝ) (w : ℝ×(ℝ×ℝ)) : ℝ :=
  ∑i,c i w*(C.timeGaussianDensityJet ε i w-C.timeGaussianDensityJet ε i (r,w.2))

theorem timeGaussianJetFreeze_measurable (ε : ℝ) (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ)
    (hc : ∀i,Measurable (c i)) (r : ℝ) : Measurable (C.timeGaussianJetFreeze ε c r) := by
  apply Finset.measurable_sum
  intro i _
  exact (hc i).mul ((C.timeGaussianDensityJet_measurable ε i).sub
    ((C.timeGaussianDensityJet_measurable ε i).comp (measurable_const.prodMk measurable_snd)))

/-- Borel scalar coefficients with an integrable time budget give real
space-time L1 products of the same six density jets. No measurability in
operator norm, or integrability of those products, is assumed. -/
theorem timeGaussianJetFreeze_integrable_bound (ε : ℝ) (hε : 0<ε)
    (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Measurable (c i))
    (K : ℝ→ℝ) (hK : Integrable K (compactTimeMeasure d.T))
    (hb : ∀ᵐs∂compactTimeMeasure d.T,∀i : Fin 6,∀z,|c i (s,z)|≤K s)
    (r : ℝ) (hr : r∈Icc 0 d.T) :
    Integrable (C.timeGaussianJetFreeze ε c r) ((compactTimeMeasure d.T).prod volume) ∧
    (∀ᵐs∂compactTimeMeasure d.T,
      (∫z,|C.timeGaussianJetFreeze ε c r (s,z)|)≤
        |K s| *(∑i : Fin 6,∫z,|C.timeGaussianDensityJet ε i (s,z)-
          C.timeGaussianDensityJet ε i (r,z)|)) := by
  have hm:=C.timeGaussianJetFreeze_measurable ε c hc r
  obtain ⟨B,hB,hbudget⟩:=C.timeGaussianDensity_uniform_W21_bound ε hε
  have hji (t : ℝ) (ht : t∈Icc 0 d.T) (i : Fin 6) :
      Integrable (fun z=>C.timeGaussianDensityJet ε i (t,z)) volume := by
    simpa only [C.timeGaussianDensityJet_actual ε hε t ht.1 i] using (hbudget t ht).1 i
  have hjs (t : ℝ) (ht : t∈Icc 0 d.T) :
      (∑i : Fin 6,∫z,|C.timeGaussianDensityJet ε i (t,z)|)≤B :=by
    simpa only [C.timeGaussianDensityJet_actual ε hε t ht.1] using (hbudget t ht).2
  have hslice : ∀ᵐs∂compactTimeMeasure d.T,
      Integrable (fun z=>C.timeGaussianJetFreeze ε c r (s,z)) volume ∧
      (∫z,|C.timeGaussianJetFreeze ε c r (s,z)|)≤
        |K s| *(∑i : Fin 6,∫z,|C.timeGaussianDensityJet ε i (s,z)-C.timeGaussianDensityJet ε i (r,z)|) ∧
      (∫z,|C.timeGaussianJetFreeze ε c r (s,z)|)≤|K s| *(2*B) := by
    filter_upwards [hb,ae_restrict_mem measurableSet_Icc] with s hs ht
    have hh:=finite_weighted_L1_bound volume (fun i z=>c i (s,z))
      (fun i z=>C.timeGaussianDensityJet ε i (s,z)-C.timeGaussianDensityJet ε i (r,z))
      (fun i=>(hc i).comp (measurable_const.prodMk measurable_id))
      (fun i=>(hji s ht i).sub (hji r hr i)) |K s|
      (fun i z=>(hs i z).trans (le_abs_self _))
    refine ⟨hh.1,hh.2,hh.2.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))⟩
    calc
      _≤∑i : Fin 6,((∫z,|C.timeGaussianDensityJet ε i (s,z)|)+
          ∫z,|C.timeGaussianDensityJet ε i (r,z)|) := by
        apply Finset.sum_le_sum
        intro i _
        rw [←integral_add (hji s ht i).abs (hji r hr i).abs]
        exact integral_mono ((hji s ht i).sub (hji r hr i)).abs
          ((hji s ht i).abs.add (hji r hr i).abs) (fun z=>abs_sub _ _)
      _≤2*B :=by rw [Finset.sum_add_distrib];linarith [hjs s ht,hjs r hr]
  have hti : Integrable (fun s=>∫z,‖C.timeGaussianJetFreeze ε c r (s,z)‖) (compactTimeMeasure d.T) := by
    apply (hK.abs.mul_const (2*B)).mono'
      hm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    filter_upwards [hslice] with s hs
    rw [Real.norm_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]
    simpa only [Real.norm_eq_abs] using hs.2.2
  refine ⟨(integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨hslice.mono (fun _ h=>h.1),hti⟩,hslice.mono (fun _ h=>h.2.1)⟩

/-- The same genuine products are integrable on every Euler cell. -/
theorem timeGaussianJetFreeze_cell_integrable (ε : ℝ) (hε : 0<ε)
    (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Measurable (c i))
    (K : ℝ→ℝ) (hK : Integrable K (compactTimeMeasure d.T))
    (hb : ∀ᵐs∂compactTimeMeasure d.T,∀i : Fin 6,∀z,|c i (s,z)|≤K s)
    (n k : ℕ) (hk : k≤n) :
    Integrable (C.timeGaussianJetFreeze ε c ((k:ℝ)*planarEulerMesh d.T n))
      ((volume.restrict (Ioc ((k:ℝ)*planarEulerMesh d.T n)
        (((k:ℝ)+1)*planarEulerMesh d.T n))).prod volume) := by
  have hle:(k:ℝ)*planarEulerMesh d.T n≤((k:ℝ)+1)*planarEulerMesh d.T n:=by
    nlinarith [planarEulerMesh_pos d.T hT n]
  have hr:=eulerCell_subset_time d.T hT n k hk ⟨le_rfl,hle⟩
  exact (C.timeGaussianJetFreeze_integrable_bound ε hε c hc K hK hb _ hr).1.mono_measure
    (Measure.prod_mono (Measure.restrict_mono
      (Ioc_subset_Icc_self.trans (eulerCell_subset_time d.T hT n k hk)) le_rfl) le_rfl)

def timeGaussianJetFreezeError (ε : ℝ) (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ) (n : ℕ) : ℝ :=
  ∑k∈Finset.range (n+1),∫s in Ioc ((k:ℝ)*planarEulerMesh d.T n)
    (((k:ℝ)+1)*planarEulerMesh d.T n),∫z,|C.timeGaussianJetFreeze ε c ((k:ℝ)*planarEulerMesh d.T n) (s,z)|

/-- A quantitative sum of actual spatial L1 errors. The only temporal
coefficient quantity is the original scalar L1 budget. -/
theorem timeGaussianJetFreezeError_bound (ε : ℝ) (hε : 0<ε)
    (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Measurable (c i))
    (K : ℝ→ℝ) (hK : Integrable K (compactTimeMeasure d.T))
    (hb : ∀ᵐs∂compactTimeMeasure d.T,∀i : Fin 6,∀z,|c i (s,z)|≤K s)
    (n : ℕ) (η : ℝ)
    (hosc : ∀k : ℕ,k≤n→∀s∈Icc ((k:ℝ)*planarEulerMesh d.T n)
      (((k:ℝ)+1)*planarEulerMesh d.T n),
      (∑i : Fin 6,∫z,|spatialTestJet (fun y=>C.timeGaussianDensity ε (s,y)) i z-
        spatialTestJet (fun y=>C.timeGaussianDensity ε ((k:ℝ)*planarEulerMesh d.T n,y)) i z|)≤η) :
    C.timeGaussianJetFreezeError ε c n≤η*(∫s in Ioc 0 d.T,|K s|) := by
  have hcell (k : ℕ) : (k:ℝ)*planarEulerMesh d.T n≤((k+1:ℕ):ℝ)*planarEulerMesh d.T n := by
    push_cast
    nlinarith [planarEulerMesh_pos d.T hT n]
  have hki (k : ℕ) (hk : k<n+1) :
      IntegrableOn (fun s=>|K s|) (Ioc ((k:ℝ)*planarEulerMesh d.T n)
        (((k:ℝ)+1)*planarEulerMesh d.T n)) :=
    (show IntegrableOn (fun s=>|K s|) (Icc 0 d.T) volume from hK.abs).mono_set
      (Ioc_subset_Icc_self.trans (eulerCell_subset_time d.T hT n k (Nat.le_of_lt_succ hk)))
  have hsum:=intervalIntegral.sum_integral_adjacent_intervals
    (a:=fun k:ℕ=>(k:ℝ)*planarEulerMesh d.T n) (n:=n+1)
    (f:=fun s=>|K s|) (fun k hk=>
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (hcell k)).mpr (by simpa using hki k hk))
  simp_rw [intervalIntegral.integral_of_le (hcell _)] at hsum
  simp only [Nat.cast_zero,zero_mul,planarEulerMesh_covers] at hsum
  rw [intervalIntegral.integral_of_le hT.le] at hsum
  calc
    _≤∑k∈Finset.range (n+1),η*(∫s in Ioc ((k:ℝ)*planarEulerMesh d.T n)
        (((k:ℝ)+1)*planarEulerMesh d.T n),|K s|) :=by
      apply Finset.sum_le_sum
      intro k hk
      have hkn:k≤n:=Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have hle:(k:ℝ)*planarEulerMesh d.T n≤((k:ℝ)+1)*planarEulerMesh d.T n:=by
        simpa only [Nat.cast_add,Nat.cast_one] using hcell k
      have hr:=eulerCell_subset_time d.T hT n k hkn ⟨le_rfl,hle⟩
      have hsμ : volume.restrict (Ioc ((k:ℝ)*planarEulerMesh d.T n)
          (((k:ℝ)+1)*planarEulerMesh d.T n))≤compactTimeMeasure d.T :=
        Measure.restrict_mono (Ioc_subset_Icc_self.trans (eulerCell_subset_time d.T hT n k hkn)) le_rfl
      have hi:=C.timeGaussianJetFreeze_cell_integrable ε hε c hc K hK hb n k hkn
      rw [←integral_const_mul]
      apply integral_mono_ae hi.abs.integral_prod_left ((hki k (Finset.mem_range.mp hk)).const_mul η)
      filter_upwards [(C.timeGaussianJetFreeze_integrable_bound ε hε c hc K hK hb _ hr).2.filter_mono
        (ae_mono hsμ),ae_restrict_mem measurableSet_Ioc] with s hsb hs
      have hst:=eulerCell_subset_time d.T hT n k hkn ⟨hs.1.le,hs.2⟩
      have ho:=hosc k hkn s ⟨hs.1.le,hs.2⟩
      simp_rw [C.timeGaussianDensityJet_actual ε hε s hst.1,
        C.timeGaussianDensityJet_actual ε hε _ hr.1] at ho
      exact hsb.trans (by simpa only [mul_comm η] using mul_le_mul_of_nonneg_left ho (abs_nonneg (K s)))
    _=η*(∫s in Ioc 0 d.T,|K s|) :=by
      rw [←Finset.mul_sum]
      congr 1
      simpa only [Nat.cast_add,Nat.cast_one] using hsum

/-- With only Borel scalar coefficients and their integrable time bound,
the sum over all Euler cells of the actual space-time L1 freezing errors
converges to zero. This does not identify these generic multipliers with
those of the variable-coefficient adjoint Euler expansion. -/
theorem timeGaussianJetFreezeError_tendsto (ε : ℝ) (hε : 0<ε)
    (c : Fin 6→ℝ×(ℝ×ℝ)→ℝ) (hc : ∀i,Measurable (c i))
    (K : ℝ→ℝ) (hK : Integrable K (compactTimeMeasure d.T))
    (hb : ∀ᵐs∂compactTimeMeasure d.T,∀i : Fin 6,∀z,|c i (s,z)|≤K s) :
    Tendsto (C.timeGaussianJetFreezeError ε c) atTop (𝓝 0) := by
  let B : ℝ:=∫s in Ioc 0 d.T,|K s|
  have hB:0≤B:=integral_nonneg (fun _=>abs_nonneg _)
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n=>ha.trans_le
      (Finset.sum_nonneg (fun k hk=>integral_nonneg (fun _=>integral_nonneg (fun _=>abs_nonneg _)))))
  · intro b hb'
    have hη:0<b/(B+1):=div_pos hb' (by linarith)
    filter_upwards [C.timeGaussianDensity_euler_cell_uniform_W21 ε hε (b/(B+1)) hη] with n hn
    apply (C.timeGaussianJetFreezeError_bound ε hε c hc K hK hb n (b/(B+1))
      (fun k hk s hs=>(hn k hk s hs).le)).trans_lt
    change b/(B+1)*B<b
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0<B+1)]
    nlinarith

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
