import LSV.ScalarClassicalFluxIdentification

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

/-- The actual classical forward operator applied to the nth spatial jet. -/
def recoveredTimeJet (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (n : ℕ) (tx : ℝ × ℝ) : ℝ :=
  (scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+2) tx+
    scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+1) tx)/2

theorem recoveredTimeJet_continuous (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) : Continuous (d.recoveredTimeJet f n) :=
  ((scalarProductJet_continuous d.a d.smooth_a _
    (fun k => d.periodicScalarExtension_continuous k σ (f k) (hlim k)) (n+2)).add
    (scalarProductJet_continuous d.a d.smooth_a _
      (fun k => d.periodicScalarExtension_continuous k σ (f k) (hlim k)) (n+1))).div_const 2

/-- Uniform convergence of time derivatives is proved from the flux jets,
not assumed as a compactness input. -/
theorem recoveredTimeJet_uniform_limit (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (x : ℝ) :
    TendstoUniformlyOn (fun m t => d.smoothedTimeJet
      (scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
        (scalarSmoothingRadius_pos d.hL (σ m))) n (t,x))
      (fun t => d.recoveredTimeJet f n (t,x)) atTop (Icc 0 d.T) := by
  obtain ⟨C,hC,hc⟩ := d.uniformScalarLimit_flux_jet_error f σ hσ hlim (n+2)
  obtain ⟨D,hD,hd⟩ := d.uniformScalarLimit_flux_jet_error f σ hσ hlim (n+1)
  have hz : Tendsto (fun m => ((C+D)/2)*scalarSmoothingRadius d.L (σ m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (C+D)/2)).mul
      ((scalarSmoothingRadius_tendsto d.L).comp hσ.tendsto_atTop)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with m hm
  intro t ht
  rw [Real.dist_eq,abs_sub_comm]
  have h₁ := hc _ (scalarSmoothingRadius_pos d.hL (σ m)) (scalarSmoothingRadius_small d.hL (σ m)) t ht x
  have h₂ := hd _ (scalarSmoothingRadius_pos d.hL (σ m)) (scalarSmoothingRadius_small d.hL (σ m)) t ht x
  dsimp only [smoothedTimeJet,recoveredTimeJet]
  calc
    _ = |((d.smoothedFlux ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
      (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative (n+2)) t x-
      scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+2) (t,x))+
      (d.smoothedFlux ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
      (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative (n+1)) t x-
      scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+1) (t,x)))/2| := by
        congr 1; ring
    _ ≤ ((C+D)/2)*scalarSmoothingRadius d.L (σ m) := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [abs_add_le
        (d.smoothedFlux ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
          (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative (n+2)) t x-
          scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+2) (t,x))
        (d.smoothedFlux ((scalarCompactKernel d.L (scalarSmoothingRadius d.L (σ m)) d.hL
          (scalarSmoothingRadius_pos d.hL (σ m))).iterDerivative (n+1)) t x-
          scalarProductJet d.a (fun k => d.periodicScalarExtension (f k)) (n+1) (t,x))]
    _ < ε := hm

/-- Classical time differentiation for EVERY spatial jet of the same density.
The assertion is on the open time interval; endpoint traces are continuous. -/
theorem periodicScalarExtension_hasDerivAt_time (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (n : ℕ) (t x : ℝ) (ht : t∈Ioo 0 d.T) :
    HasDerivAt (fun s => d.periodicScalarExtension (f n) (s,x))
      (d.recoveredTimeJet f n (t,x)) t := by
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo
    ((d.recoveredTimeJet_uniform_limit f σ hσ hlim n x).mono Ioo_subset_Icc_self)
  · exact Eventually.of_forall (fun m s hs => d.smoothedDensity_jet_hasDerivAt_time _ n s hs x)
  · intro s hs
    have h := (d.periodicScalarExtension_uniform_limit n σ (f n) (hlim n)).tendsto_at (s,x)
    simpa only [projIcc_of_mem _ (Ioo_subset_Icc_self hs)] using h
  · exact ht

end SmoothPeriodicScalarInput
end
end LSV
