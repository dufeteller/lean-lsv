import LSV.ScalarEulerBracketError
import LSV.ScalarEulerUnitPath

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal BigOperators
set_option autoImplicit false
namespace LSV
noncomputable section
namespace OriginalLSVCoefficientValues

theorem original_scalar_extended_lipschitz (d : OriginalLSVCoefficientValues)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ L : ℝ≥0,∀ᵐ t ∂volume,LipschitzWith L
      (fun x=>extendedFactorDiffusion d.T d.amin d.a (t,x)) := by
  obtain ⟨L,_,hL⟩ := original_scalar_spatial_lipschitz d.T d.amin d.amax K d.amin_pos
    d.amin_le_amax hK d.a D DD d.a_measurable hD hDD d.a_bounds hb hsec hc
  refine ⟨L,?_⟩
  have he := (ae_restrict_iff' measurableSet_Icc).mp hL
  filter_upwards [he] with t ht
  by_cases ht' : t∈Icc 0 d.T
  · simpa only [extendedFactorDiffusion,ite_eq_left ht'] using (ht ht').1
  · simpa only [extendedFactorDiffusion,ite_eq_right ht'] using
      (LipschitzWith.const d.amin).weaken (show 0≤L from bot_le)

def scalarEulerOriginalBracket (d : OriginalLSVCoefficientValues)
    (N : ℕ) (h t : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∫ s in Ioc 0 t,extendedFactorDiffusion d.T d.amin d.a (s,scalarPolygonal N h z s)

/-- The compensator error has a uniform fourth-moment estimate under the
actual Euler laws. The constant is derived from the original H1 hypotheses. -/
theorem scalarEuler_original_bracket_consistency (d : OriginalLSVCoefficientValues)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x))) :
    ∃ C : ℝ,0≤C ∧ ∀ (μ₀ : ProbabilityMeasure ℝ) (N n : ℕ),n≤N→
      ∀ h : ℝ,0<h→(n:ℝ)*h≤d.T→
      (∫⁻ z,ENNReal.ofReal ((d.scalarEulerOriginalBracket N h ((n:ℝ)*h) z-
        d.scalarEulerBracket h n z)^4)
        ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))≤
        ENNReal.ofReal (C*((n:ℝ)*h)^4*h^2) := by
  obtain ⟨L,hL⟩ := d.original_scalar_extended_lipschitz D DD K hK hD hDD hb hsec hc
  let C₀ := 48*Real.exp (d.amax/2*(1+Real.sqrt d.T))
  refine ⟨(L:ℝ)^4*C₀,by dsimp [C₀]; positivity,?_⟩
  intro μ₀ N n hn h hh hnT
  have haB : ∀ sx,|extendedFactorDiffusion d.T d.amin d.a sx|≤d.amax := by
    intro sx
    have he := local_variance_time_extension_bounds d.T d.amin d.amax
      d.amin_le_amax d.a d.a_bounds sx
    rw [abs_of_nonneg (d.amin_pos.le.trans he.1)]
    exact he.2
  have he (z : ℕ → ℝ) : (d.scalarEulerOriginalBracket N h ((n:ℝ)*h) z-
      d.scalarEulerBracket h n z)^4≤(L:ℝ)^4*(h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4 := by
    have hb' := scalarPolygonal_bracket_error (extendedFactorDiffusion d.T d.amin d.a)
      (extendedFactorDiffusion_measurable d.T d.amin d.a d.a_measurable)
      d.amax haB L hL N n hn h hh z
    rw [← d.scalarEulerBracket_integrated_coefficient h hh n z] at hb'
    change |d.scalarEulerOriginalBracket N h ((n:ℝ)*h) z-d.scalarEulerBracket h n z|≤_ at hb'
    have hp := pow_le_pow_left₀ (abs_nonneg _) hb' 4
    have ha (x : ℝ) : |x|^4=x^4 := by
      calc |x|^4=(|x|^2)^2 := by ring
        _ = (x^2)^2 := by rw [sq_abs]
        _ = x^4 := by ring
    rw [ha] at hp
    exact hp.trans_eq (by ring)
  calc (∫⁻ z,ENNReal.ofReal ((d.scalarEulerOriginalBracket N h ((n:ℝ)*h) z-
          d.scalarEulerBracket h n z)^4) ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)))
      ≤∫⁻ z,ENNReal.ofReal ((L:ℝ)^4*(h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4)
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ)) :=
            lintegral_mono (fun z=>ENNReal.ofReal_le_ofReal (he z))
    _ = ENNReal.ofReal ((L:ℝ)^4)*
        (∫⁻ z,ENNReal.ofReal ((h*(∑ k∈Finset.range n,|z (k+1)-z k|))^4)
          ∂(d.scalarEulerTrajectoryLaw h μ₀ : Measure (ℕ → ℝ))) := by
      simp_rw [ENNReal.ofReal_mul (by positivity : 0≤(L:ℝ)^4)]
      rw [lintegral_const_mul _ (by fun_prop)]
    _ ≤ ENNReal.ofReal ((L:ℝ)^4)*ENNReal.ofReal (C₀*((n:ℝ)*h)^4*h^2) :=
      mul_le_mul' le_rfl (d.scalarEuler_bracket_error_budget h hh μ₀ n hnT)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity : 0≤(L:ℝ)^4)]
      congr 1; ring

/-- For every choice of grid times on the refining meshes, the actual
compensator error tends to zero in fourth moment. -/
theorem scalarEuler_original_bracket_error_tendsto (d : OriginalLSVCoefficientValues) (hT : 0<d.T)
    (D DD : ℝ × ℝ → ℝ) (K : ℝ) (hK : 0≤K) (hD : Measurable D) (hDD : Measurable DD)
    (hb : ∀ᵐ z ∂volume.restrict {z : ℝ × ℝ | z.1∈Icc 0 d.T},|D z|+|DD z|≤K)
    (hsec : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),
      HasWeakScalarDerivative (fun x=>d.a (t,x)) (fun x=>D (t,x)) ∧
      HasWeakScalarDerivative (fun x=>D (t,x)) (fun x=>DD (t,x)))
    (hc : ∀ᵐ t ∂volume.restrict (Icc 0 d.T),Continuous (fun x=>d.a (t,x)))
    (μ₀ : ProbabilityMeasure ℝ) (j : ℕ → ℕ) (hj : ∀ n,j n≤n+1) :
    Tendsto (fun n=>∫⁻ z,ENNReal.ofReal
      ((d.scalarEulerOriginalBracket (n+1) (d.scalarEulerMesh n) ((j n:ℝ)*d.scalarEulerMesh n) z-
        d.scalarEulerBracket (d.scalarEulerMesh n) (j n) z)^4)
      ∂(d.scalarEulerTrajectoryLaw (d.scalarEulerMesh n) μ₀ : Measure (ℕ → ℝ))) atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := d.scalarEuler_original_bracket_consistency D DD K hK hD hDD hb hsec hc
  have hgrid (n : ℕ) : (j n:ℝ)*d.scalarEulerMesh n≤d.T := by
    rw [← d.scalarEulerMesh_covers n]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj n) (d.scalarEulerMesh_pos hT n).le
  have ht : Tendsto (fun n=>C*d.T^4*(d.scalarEulerMesh n)^2) atTop (𝓝 0) := by
    simpa using (d.scalarEulerMesh_tendsto_zero.pow 2).const_mul (C*d.T^4)
  have ht' : Tendsto (fun n=>ENNReal.ofReal (C*d.T^4*(d.scalarEulerMesh n)^2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0:ℝ)).comp ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun n=>bot_le) (fun n=>?_)
  apply (hbound μ₀ (n+1) (j n) (hj n) _ (d.scalarEulerMesh_pos hT n) (hgrid n)).trans
  apply ENNReal.ofReal_le_ofReal
  gcongr
  · exact mul_nonneg (Nat.cast_nonneg _) (d.scalarEulerMesh_pos hT n).le
  · exact hgrid n

end OriginalLSVCoefficientValues
end
end LSV
