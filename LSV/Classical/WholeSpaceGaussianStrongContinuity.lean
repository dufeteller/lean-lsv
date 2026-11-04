import LSV.SpatialGaussianStrongContinuity
import LSV.Classical.WholeSpaceTimeGaussianRegularization
import LSV.PlanarEulerGridTimes

open MeasureTheory Set Filter
open scoped Topology BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues
namespace WholeSpaceDensityCurve
variable {d : OriginalLSVCoefficientValues} {hT : 0<d.T} {lam : ℝ} {hlam : 0≤lam}
    {μ₀ : ProbabilityMeasure (ℝ×ℝ)} (C : d.WholeSpaceDensityCurve hT lam hlam μ₀)

/-- The same Gaussian density used by the real regularised FP equation
is continuous in the strong L1 topology, including its initial value. -/
theorem timeGaussianDensity_L1_continuous (ε : ℝ) (hε : 0<ε) :
    Continuous (fun t : Icc (0:ℝ) d.T=>
      spatialGaussianLawL1 (C.law t) (ε*(1+t.1))
        (mul_pos hε (by linarith [t.2.1]))) :=
  spatialGaussianLawL1_continuous (fun t : Icc (0:ℝ) d.T=>C.law t)
    (C.continuous.comp continuous_subtype_val) (fun t=>ε*(1+t.1)) (by fun_prop)
    (fun t=>mul_pos hε (by linarith [t.2.1]))

/-- Uniform strong time modulus for the actual smoothed density. No
continuity of b, eta, rho or a in time is used. The modulus may depend on
ε and on the actual law curve. -/
theorem timeGaussianDensity_uniform_L1_modulus (ε : ℝ) (hε : 0<ε) :
    ∀η : ℝ,0<η→∃δ : ℝ,0<δ ∧ ∀s∈Icc (0:ℝ) d.T,∀t∈Icc (0:ℝ) d.T,
      |s-t|<δ→(∫z,|C.timeGaussianDensity ε (s,z)-C.timeGaussianDensity ε (t,z)|)<η := by
  intro η hη
  obtain ⟨δ,hδ,hd⟩:=spatialGaussianLawDensity_uniform_L1_modulus
    (fun t : Icc (0:ℝ) d.T=>C.law t) (C.continuous.comp continuous_subtype_val)
    (fun t=>ε*(1+t.1)) (by fun_prop) (fun t=>mul_pos hε (by linarith [t.2.1])) η hη
  refine ⟨δ,hδ,?_⟩
  intro s hs t ht hst
  exact hd ⟨s,hs⟩ ⟨t,ht⟩ (by simpa only [Subtype.dist_eq,Real.dist_eq] using hst)

/-- On every Euler cell, freezing the true density at the left endpoint
has a uniformly vanishing L1 error, even in the first cell. This is a
strong-density statement, not merely convergence against smooth tests. -/
theorem timeGaussianDensity_euler_cell_uniform_L1 (ε : ℝ) (hε : 0<ε)
    (η : ℝ) (hη : 0<η) :
    ∀ᶠn : ℕ in atTop,∀k : ℕ,k≤n→∀s : ℝ,
      s∈Icc ((k:ℝ)*planarEulerMesh d.T n) (((k:ℝ)+1)*planarEulerMesh d.T n)→
      (∫z,|C.timeGaussianDensity ε (s,z)-
        C.timeGaussianDensity ε ((k:ℝ)*planarEulerMesh d.T n,z)|)<η := by
  obtain ⟨δ,hδ,hd⟩:=C.timeGaussianDensity_uniform_L1_modulus ε hε η hη
  have hev:= (planarEulerMesh_tendsto_zero d.T).eventually (gt_mem_nhds hδ)
  filter_upwards [hev] with n hn
  intro k hk s hs
  have hh:0<planarEulerMesh d.T n:=planarEulerMesh_pos d.T hT n
  have hleft : 0≤(k:ℝ)*planarEulerMesh d.T n:=mul_nonneg (Nat.cast_nonneg k) hh.le
  have hright : ((k:ℝ)+1)*planarEulerMesh d.T n≤d.T := by
    calc _≤((n:ℝ)+1)*planarEulerMesh d.T n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hh.le
      _=d.T:=by simpa only [Nat.cast_add,Nat.cast_one] using planarEulerMesh_covers d.T n
  apply hd s ⟨hleft.trans hs.1,hs.2.trans hright⟩
    ((k:ℝ)*planarEulerMesh d.T n) ⟨hleft,(by linarith [hh.le])⟩
  rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
  have he : s-(k:ℝ)*planarEulerMesh d.T n≤planarEulerMesh d.T n:=by nlinarith [hs.2]
  exact he.trans_lt hn

/-- The mesh-weighted total adjacent-time L1 oscillation tends to zero.
This does not assert that the unweighted sum, or an Euler adjoint total
variation defect, tends to zero. -/
theorem timeGaussianDensity_euler_weighted_L1_oscillation (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>planarEulerMesh d.T n *
      ∑k∈Finset.range (n+1),∫z,|C.timeGaussianDensity ε
        ((((k:ℝ)+1)*planarEulerMesh d.T n),z)-
        C.timeGaussianDensity ε (((k:ℝ)*planarEulerMesh d.T n),z)|)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n=>ha.trans_le (by
      apply mul_nonneg (planarEulerMesh_pos d.T hT n).le
      exact Finset.sum_nonneg (fun _ _=>integral_nonneg (fun _=>abs_nonneg _))))
  · intro b hb
    have hη : 0<b/(d.T+1):=div_pos hb (by linarith)
    filter_upwards [C.timeGaussianDensity_euler_cell_uniform_L1 ε hε (b/(d.T+1)) hη]
      with n hn
    have hh:0<planarEulerMesh d.T n:=planarEulerMesh_pos d.T hT n
    have hsum :
        (∑k∈Finset.range (n+1),∫z,|C.timeGaussianDensity ε
          ((((k:ℝ)+1)*planarEulerMesh d.T n),z)-
          C.timeGaussianDensity ε (((k:ℝ)*planarEulerMesh d.T n),z)|)≤
        ((n+1:ℕ):ℝ)*(b/(d.T+1)) := by
      calc
        _≤∑k∈Finset.range (n+1),b/(d.T+1) := by
          apply Finset.sum_le_sum
          intro k hk
          exact (hn k (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)) _
            ⟨by nlinarith [hh.le],le_rfl⟩).le
        _=_:=by simp
    have hmul:=mul_le_mul_of_nonneg_left hsum hh.le
    have hc : planarEulerMesh d.T n*(((n+1:ℕ):ℝ)*(b/(d.T+1)))=
        d.T*(b/(d.T+1)):=by rw [←mul_assoc,mul_comm (planarEulerMesh d.T n),planarEulerMesh_covers]
    rw [hc] at hmul
    apply hmul.trans_lt
    have hden:0<d.T+1:=by linarith
    rw [←mul_div_assoc,div_lt_iff₀ hden]
    nlinarith

end WholeSpaceDensityCurve
end OriginalLSVCoefficientValues
end
end LSV
