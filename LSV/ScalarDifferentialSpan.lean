import LSV.ScalarWeakTimeProduct

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- Finite smooth-coefficient combinations of the actual spatial weak
derivatives. This is a generated class of functions, not an assumption of
regularity or of a solution. It is stable under both weak derivatives. -/
inductive ScalarDifferentialSpan (d : SmoothPeriodicScalarInput) : (ℝ × ℝ → ℝ) → Prop
  | derivative (k : ℕ) : ScalarDifferentialSpan d (d.spatialWeakDerivative k)
  | add {f g : ℝ × ℝ → ℝ} (hf : ScalarDifferentialSpan d f) (hg : ScalarDifferentialSpan d g) :
      ScalarDifferentialSpan d (fun tx => f tx+g tx)
  | mul (a : scalarPeriodicTests d.L) {f : ℝ × ℝ → ℝ} (hf : ScalarDifferentialSpan d f) :
      ScalarDifferentialSpan d (fun tx => a tx*f tx)

namespace ScalarDifferentialSpan
variable {d : SmoothPeriodicScalarInput} {f : ℝ × ℝ → ℝ}

theorem integrable (h : ScalarDifferentialSpan d f) : Integrable f (activePriceMeasure d.T d.L) := by
  induction h with
  | derivative k => exact d.spatialWeakDerivative_integrable k
  | add hf hg ihf ihg => exact ihf.add ihg
  | @mul a f hf ih =>
    simpa only [mul_comm] using scalar_periodic_product_integrable d.T d.L f a ih a.property.1.continuous

theorem square (h : ScalarDifferentialSpan d f) :
    Integrable (fun tx => (f tx)^2) (activePriceMeasure d.T d.L) := by
  induction h with
  | derivative k => exact d.spatialWeakDerivative_square k
  | add hf hg ihf ihg =>
    exact integrable_square_add hf.integrable.aestronglyMeasurable hg.integrable.aestronglyMeasurable ihf ihg
  | @mul a f hf ih =>
    exact scalar_periodic_square_product_integrable d.T d.L f a ih a.property.1.continuous

theorem productJet (a : scalarPeriodicTests d.L) (F : ℕ → ℝ × ℝ → ℝ)
    (hF : ∀ k, ScalarDifferentialSpan d (F k)) (n : ℕ) :
    ScalarDifferentialSpan d (scalarProductJet a F n) := by
  induction n generalizing a F with
  | zero => exact .mul a (hF 0)
  | succ n ih =>
    exact .add (ih (scalarDerivativeTest d.L a) F hF)
      (ih a (fun k => F (k+1)) (fun k => hF (k+1)))

theorem generator (k : ℕ) : ScalarDifferentialSpan d (scalarJetTimeRhs d.a d.spatialWeakDerivative k) := by
  let a : scalarPeriodicTests d.L := ⟨d.a,d.smooth_a,d.periodic_a⟩
  let c : scalarPeriodicTests d.L := ⟨fun _ => (1/2:ℝ),contDiff_const,fun _ _ => rfl⟩
  have h := mul c (add
    (productJet a d.spatialWeakDerivative (fun i => derivative i) (k+2))
    (productJet a d.spatialWeakDerivative (fun i => derivative i) (k+1)))
  convert h using 1
  funext tx
  dsimp [scalarJetTimeRhs,c,a]
  ring

theorem exists_space_derivative (h : ScalarDifferentialSpan d f) :
    ∃ g, ScalarDifferentialSpan d g ∧ HasScalarPeriodicWeakDerivative d.T d.L f g := by
  induction h with
  | derivative k => exact ⟨d.spatialWeakDerivative (k+1),derivative (k+1),d.spatialWeakDerivative_derivative k⟩
  | @add f g hf hg ihf ihg =>
    obtain ⟨F,hF,hdF⟩ := ihf
    obtain ⟨G,hG,hdG⟩ := ihg
    exact ⟨fun tx => F tx+G tx,add hF hG,scalar_periodic_weak_add d.T d.L f F g G hdF hdG⟩
  | @mul a f hf ih =>
    obtain ⟨F,hF,hdF⟩ := ih
    exact ⟨fun tx => a tx*F tx+partialY (a : ℝ × ℝ → ℝ) tx*f tx,
      add (mul a hF) (mul (scalarDerivativeTest d.L a) hf),
      scalar_periodic_weak_product d.T d.L f F a hdF a.property.1 a.property.2⟩

theorem exists_time_derivative (h : ScalarDifferentialSpan d f) :
    ∃ g, ScalarDifferentialSpan d g ∧ HasScalarPeriodicWeakTimeDerivative d.T d.L f g := by
  induction h with
  | derivative k =>
    exact ⟨scalarJetTimeRhs d.a d.spatialWeakDerivative k,generator k,d.spatialWeakDerivative_time_derivative k⟩
  | @add f g hf hg ihf ihg =>
    obtain ⟨F,hF,hdF⟩ := ihf
    obtain ⟨G,hG,hdG⟩ := ihg
    exact ⟨fun tx => F tx+G tx,add hF hG,scalar_periodic_weak_time_add d.T d.L f F g G hdF hdG⟩
  | @mul a f hf ih =>
    obtain ⟨F,hF,hdF⟩ := ih
    let aTime : scalarPeriodicTests d.L := ⟨partialX (a : ℝ × ℝ → ℝ),
      smooth_partialX _ a.property.1,partialX_spatial_periodic _ a.property.1 d.L a.property.2⟩
    exact ⟨fun tx => a tx*F tx+partialX (a : ℝ × ℝ → ℝ) tx*f tx,
      add (mul a hF) (mul aTime hf),
      scalar_periodic_weak_time_product d.T d.L f F a hdF a.property.1 a.property.2⟩

end ScalarDifferentialSpan
end
end LSV
