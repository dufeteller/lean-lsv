import LSV.UniformGridSources

open MeasureTheory Set
open scoped ContDiff BigOperators
namespace LSV
noncomputable section

/-- Telescoping is proved for the actual finite indexing used by the scheme. -/
theorem finite_grid_entropy_telescope {N : ℕ} (E : Fin (N+1) → ℝ) :
    (∑ i : Fin N, (E i.succ-E i.castSucc))=E (Fin.last N)-E 0 := by
  rw [Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_succ E
  have h2 := Fin.sum_univ_castSucc E
  linarith

theorem finite_grid_energy_sum {N : ℕ} (E : Fin (N+1) → ℝ) (P D : Fin N → ℝ) (τ G : ℝ)
    (he : ∀ i, E i.succ-E i.castSucc+P i+D i ≤ τ*G) :
    (∑ i, P i)+(∑ i, D i) ≤ E 0-E (Fin.last N)+(N:ℝ)*τ*G := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  rw [finite_grid_entropy_telescope E] at hh
  nlinarith

theorem finite_grid_entropy_prefix {N : ℕ} (E : Fin (N+1) → ℝ) (P D : Fin N → ℝ) (τ G : ℝ)
    (hP : ∀ i, 0 ≤ P i) (hD : ∀ i, 0 ≤ D i)
    (he : ∀ i, E i.succ-E i.castSucc+P i+D i ≤ τ*G) :
    ∀ k, E k ≤ E 0+(k.val:ℝ)*τ*G := by
  apply Fin.induction
  · simp
  · intro i hi
    have hh := he i
    have hp := hP i
    have hd := hD i
    simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one] at *
    nlinarith

namespace SmoothPeriodicScalarCurve

theorem total_grid_time (g : SmoothPeriodicScalarCurve) (N : ℕ) (hN : 0 < N) :
    (N:ℝ)*g.tau N=g.T := by
  dsimp [tau]
  field_simp

/-- Uniform energy estimates for ACTUALLY CONSTRUCTED Fourier grids.
Sources are not an extra premise: they were derived from primitive smooth
factor profiles and scalar bounds. The same chosen coefficients carry the
finite residual equations, H4 penalty, dissipation and entropy estimates. -/
theorem finite_fourier_grid_uniform_energy (g : SmoothPeriodicScalarCurve) (hg : g.SmoothFactorTimeProfile) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ N (hN : 0 < N) m κ, 0 < κ →
      ∃ (D : Fin (N+1) → TorusLSVData)
        (c : Fin N → (g.toScalarGrid N hN).Coefficients m),
        D 0=g.initial ∧
        (∀ k, (D k).Lx=g.initial.Lx ∧ (D k).Ly=g.initial.Ly ∧
          (D k).q=(fun x => g.q (g.time N k,x))) ∧
        (∀ k, rectIntegral g.initial.Lx g.initial.Ly (fun x y => (D k).p (x,y))=1) ∧
        (∀ i : Fin N, (g.toScalarGrid N hN).Step m κ i (D i.castSucc) (D i.succ)) ∧
        (∀ i, D i.succ=(g.toScalarGrid N hN).candidate m i (c i) ∧
          ((g.toScalarGrid N hN).coeff i).penalizedFiniteResidual
            ((g.toScalarGrid N hN).q i.succ) (D i.castSucc).p (g.tau N) κ
            ((g.toScalarGrid N hN).basisFunctions m) (c i)=0) ∧
        (∀ k, (D k).conditionalEntropy ≤ g.initial.conditionalEntropy+g.T*G) ∧
        (∑ i : Fin N, g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
          (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (c i)))+
        (∑ i : Fin N, g.tau N*(1-g.rhoStar)*(D i.succ).dissipation/8) ≤
          g.initial.conditionalEntropy+Real.log g.initial.Ly+g.T*G := by
  obtain ⟨G,hG,hsource⟩ := g.solved_grid_sources_uniform hg
  refine ⟨G,hG,?_⟩
  intro N hN m κ hκ
  obtain ⟨D,hD0,hprofile,hmass,hsteps⟩ := g.finite_fourier_grid_from_scalar_curve N hN m κ hκ
  have hex (i : Fin N) := hsteps i
  choose c hcEq hcZero hcEnergy using hex
  let E : Fin (N+1) → ℝ := fun k => (D k).conditionalEntropy
  let P : Fin N → ℝ := fun i => g.tau N*κ*h4Energy g.initial.Lx g.initial.Ly
    (finiteEntropyPotential ((g.toScalarGrid N hN).basisFunctions m) (c i))
  let W : Fin N → ℝ := fun i => g.tau N*(1-g.rhoStar)*(D i.succ).dissipation/8
  have hτ := g.tau_positive N hN
  have hgap : 0 < 1-g.rhoStar := sub_pos.mpr g.rhoStar_lt_one
  have hP (i : Fin N) : 0 ≤ P i := by
    exact mul_nonneg (mul_nonneg hτ.le hκ.le) (h4Energy_nonnegative _ _ _)
  have hW (i : Fin N) : 0 ≤ W i := by
    exact div_nonneg (mul_nonneg (mul_nonneg hτ.le hgap.le) (D i.succ).dissipation_nonnegative) (by norm_num)
  have henergy (i : Fin N) : E i.succ-E i.castSucc+P i+W i ≤ g.tau N*G := by
    have hh := hcEnergy i
    have hs := mul_le_mul_of_nonneg_left (hsource N hN m κ D hsteps i) hτ.le
    apply hh.trans
    change g.tau N*(2*(D i.succ).sourceH+(D i.succ).sourceJ/2+(D i.succ).sourceHx/2)/(1-g.rhoStar) ≤ g.tau N*G
    dsimp [TorusLSVData.entropySource] at hs
    convert hs using 1 <;> ring
  have hlower (k : Fin (N+1)) : -Real.log g.initial.Ly ≤ E k := by
    have hs := (D k).shiftedConditionalEntropy_nonnegative
    have hmass' : (∫ x in Icc 0 (D k).Lx, (D k).q x)=1 := by
      rw [(hprofile k).1,(hprofile k).2.2]
      exact g.mass_q _ (g.time_mem N hN k)
    dsimp [TorusLSVData.shiftedConditionalEntropy] at hs
    rw [hmass',(hprofile k).2.1,one_mul] at hs
    exact (neg_le_iff_add_nonneg).mpr hs
  have hE0 : E 0=g.initial.conditionalEntropy := by dsimp [E]; rw [hD0]
  have hupper (k : Fin (N+1)) : E k ≤ g.initial.conditionalEntropy+g.T*G := by
    have hh := finite_grid_entropy_prefix E P W (g.tau N) G hP hW henergy k
    rw [hE0] at hh
    have hk : (k.val:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt)
    have hb := mul_le_mul_of_nonneg_right hk (mul_nonneg hτ.le hG)
    have ht := g.total_grid_time N hN
    nlinarith
  have hsum := finite_grid_energy_sum E P W (g.tau N) G henergy
  have hl := hlower (Fin.last N)
  rw [hE0,g.total_grid_time N hN] at hsum
  refine ⟨D,c,hD0,hprofile,hmass,hsteps,fun i => ⟨hcEq i,hcZero i⟩,hupper,?_⟩
  change (∑ i, P i)+(∑ i, W i) ≤ _
  linarith
end SmoothPeriodicScalarCurve
end
end LSV
