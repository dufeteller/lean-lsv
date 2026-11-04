import LSV.ScalarParabolicMinimum

open MeasureTheory Set Filter
open scoped Topology ContDiff BoundedContinuousFunction
set_option autoImplicit false
namespace LSV
noncomputable section
namespace SmoothPeriodicScalarInput

theorem periodicScalarExtension_initial (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop)
    (x : ℝ) : d.periodicScalarExtension (f 0) (0,x)=d.r x := by
  let y := scalarCellRepresentative d.L ((x/d.L : ℝ) : UnitAddCircle)
  have hy := scalarCellRepresentative_mem d.L d.hL ((x/d.L : ℝ) : UnitAddCircle)
  rw [← scalar_periodic_representative d.L d.hL _ (d.periodicScalarExtension_periodic (f 0) 0) x]
  rw [d.periodicScalarExtension_eq_cell 0 σ (f 0) (hlim 0) 0 y ⟨le_rfl,d.hT.le⟩ hy,
    d.uniformScalarLimit_initial σ hσ (f 0) (hlim 0) y hy]
  exact scalar_periodic_representative d.L d.hL _ d.periodic_r x

/-- Strict positivity follows from an exponential lower barrier and a proved
periodic minimum principle. Constants here concern a FIXED smoothed torus. -/
theorem periodicScalarExtension_positive (d : SmoothPeriodicScalarInput)
    (f : ℕ → (ScalarClosedCylinder d.T d.L →ᵇ ℝ)) (σ : ℕ → ℕ) (hσ : StrictMono σ)
    (hlim : ∀ n, TendstoUniformly (fun m z => d.compactSmoothedJet n (σ m) z) (f n) atTop) :
    ∀ t∈Icc 0 d.T, ∀ x, 0<d.periodicScalarExtension (f 0) (t,x) := by
  let Q := fun k => d.periodicScalarExtension (f k)
  have hq (k : ℕ) : Continuous (Q k) := d.periodicScalarExtension_continuous k σ (f k) (hlim k)
  have hnonneg (tx : ℝ × ℝ) : 0≤Q 0 tx := d.uniformScalarLimit_nonnegative σ (f 0) (hlim 0) _
  let R := fun tx => (partialY (partialY d.a) tx+partialY d.a tx)/2
  have hR : Continuous R := ((smooth_partialY _ (smooth_partialY _ d.smooth_a)).continuous.add
    (smooth_partialY _ d.smooth_a).continuous).div_const 2
  have hpR (t : ℝ) : Function.Periodic (fun x => R (t,x)) d.L := by
    intro x
    have h₁ := partialY_spatial_periodic _ (smooth_partialY _ d.smooth_a) d.L
      (partialY_spatial_periodic _ d.smooth_a d.L d.periodic_a) t x
    have h₂ := partialY_spatial_periodic _ d.smooth_a d.L d.periodic_a t x
    exact congrArg (fun u : ℝ => u/2) (congrArg₂ (·+·) h₁ h₂)
  obtain ⟨C,hC,hb⟩ := periodic_cylinder_abs_bound d.T d.L d.hL R hR hpR
  obtain ⟨m,M,hm,hM,hr⟩ := positive_periodic_cylinder_bounds d.T d.L d.hL
    (fun tx => d.r tx.2) (d.smooth_r.continuous.comp continuous_snd)
    (fun _ _ x => d.positive_r x) (fun _ => d.periodic_r)
  let E := fun t => Real.exp (C*t)
  let U := fun tx : ℝ × ℝ => E tx.1*Q 0 tx
  let V := fun tx : ℝ × ℝ => E tx.1*Q 1 tx
  let W := fun tx : ℝ × ℝ => E tx.1*Q 2 tx
  let H := fun tx : ℝ × ℝ => E tx.1*(C*Q 0 tx+d.recoveredTimeJet f 0 tx)
  have hE : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hU : Continuous U := (hE.comp continuous_fst).mul (hq 0)
  have hpU (t : ℝ) : Function.Periodic (fun x => U (t,x)) d.L :=
    fun x => congrArg (fun u : ℝ => E t*u) (d.periodicScalarExtension_periodic (f 0) t x)
  have hx (t x : ℝ) : HasDerivAt (fun y => U (t,y)) (V (t,x)) x :=
    (d.periodicScalarExtension_hasDerivAt f σ hlim 0 t x).const_mul (E t)
  have hxx (t x : ℝ) : HasDerivAt (fun y => V (t,y)) (W (t,x)) x :=
    (d.periodicScalarExtension_hasDerivAt f σ hlim 1 t x).const_mul (E t)
  have ht (t : ℝ) (ht : t∈Icc 0 d.T) (x : ℝ) :
      HasDerivWithinAt (fun s => U (s,x)) (H (t,x)) (Icc 0 d.T) t := by
    have hd := (((hasDerivAt_id t).const_mul C).exp.hasDerivWithinAt).mul
      (d.periodicScalarExtension_hasDerivWithinAt_time f σ hσ hlim 0 t x ht)
    convert hd using 1 <;> dsimp [H,E,U,Q] <;> first | rfl | ring
  have hPDE (t : ℝ) (ht : t∈Icc 0 d.T) (x : ℝ) :
      d.a (t,x)/2*W (t,x)+(partialY d.a (t,x)+d.a (t,x)/2)*V (t,x)≤H (t,x) := by
    have hb' : 0≤C+R (t,x) := by have hh := (abs_le.mp (hb t ht x)).1; linarith
    have hn := mul_nonneg (mul_nonneg (Real.exp_pos (C*t)).le hb') (hnonneg (t,x))
    have he : H (t,x)-(d.a (t,x)/2*W (t,x)+(partialY d.a (t,x)+d.a (t,x)/2)*V (t,x))=
        Real.exp (C*t)*(C+R (t,x))*Q 0 (t,x) := by
      dsimp [H,W,V,E,R,recoveredTimeJet,scalarProductJet,Q]
      ring
    linarith
  have hinit (x : ℝ) : m≤U (0,x) := by
    dsimp [U,E,Q]
    rw [mul_zero,Real.exp_zero,one_mul,d.periodicScalarExtension_initial f σ hσ hlim x]
    exact (hr 0 ⟨le_rfl,d.hT.le⟩ x).1
  have hmin := scalar_periodic_parabolic_minimum d.T d.L m d.hT d.hL U V W H
    (fun tx => d.a tx/2) (fun tx => partialY d.a tx+d.a tx/2) hU hpU hx hxx ht
    (fun t _ x => (div_pos (d.positive_a (t,x)) (by norm_num)).le) hPDE hinit
  intro t ht x
  have hh : 0<E t*Q 0 (t,x) := hm.trans_le (hmin t ht x)
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (C*t))).mp hh

end SmoothPeriodicScalarInput
end
end LSV
