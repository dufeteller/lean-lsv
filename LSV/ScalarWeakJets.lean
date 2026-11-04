import LSV.ScalarParabolicL2

open MeasureTheory Set
open scoped ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A finite chain of genuine spatial weak derivatives of a specified
density. This is auxiliary proof data, constructed below, not a new input
to the scalar existence theorem. Values beyond n carry no assertion. -/
structure ScalarWeakJet (T L : ℝ) (q : ℝ × ℝ → ℝ) (n : ℕ) where
  value : ℕ → ℝ × ℝ → ℝ
  zero : value 0=q
  integrable : ∀ k≤n, Integrable (value k) (activePriceMeasure T L)
  square : ∀ k≤n, Integrable (fun tx => (value k tx)^2) (activePriceMeasure T L)
  derivative : ∀ k<n, HasScalarPeriodicWeakDerivative T L (value k) (value (k+1))

/-- Recursive Leibniz expression, avoiding any assumption that q has
classical derivatives. -/
def scalarProductJet (a : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun tx => a tx*f 0 tx
  | n+1 => fun tx => scalarProductJet (partialY a) f n tx+
      scalarProductJet a (fun k => f (k+1)) n tx

/-- The product jet with its highest order term removed. At order n it
depends only on derivatives of q of order strictly smaller than n. -/
def scalarLowerProductJet (a : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => fun _ => 0
  | n+1 => fun tx => scalarProductJet (partialY a) f n tx+
      scalarLowerProductJet a (fun k => f (k+1)) n tx

theorem scalarProductJet_decomposition (a : ℝ × ℝ → ℝ) (f : ℕ → ℝ × ℝ → ℝ)
    (n : ℕ) : scalarProductJet a f n=fun tx => a tx*f n tx+scalarLowerProductJet a f n tx := by
  induction n generalizing a f with
  | zero => simp [scalarProductJet,scalarLowerProductJet]
  | succ n ih =>
    funext tx
    simp only [scalarProductJet,scalarLowerProductJet,ih]
    ring

theorem scalarProductJet_integrable (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (f : ℕ → ℝ × ℝ → ℝ) (n : ℕ)
    (hi : ∀ k≤n, Integrable (f k) (activePriceMeasure T L)) :
    Integrable (scalarProductJet a f n) (activePriceMeasure T L) := by
  induction n generalizing a f with
  | zero =>
    simpa only [scalarProductJet,mul_comm] using
      scalar_periodic_product_integrable T L (f 0) a (hi 0 le_rfl) ha.continuous
  | succ n ih =>
    exact (ih _ (smooth_partialY a ha) f (fun k hk => hi k (by omega))).add
      (ih a ha (fun k => f (k+1)) (fun k hk => hi (k+1) (by omega)))

theorem scalarProductJet_square (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (f : ℕ → ℝ × ℝ → ℝ) (n : ℕ)
    (hi : ∀ k≤n, Integrable (f k) (activePriceMeasure T L))
    (hs : ∀ k≤n, Integrable (fun tx => (f k tx)^2) (activePriceMeasure T L)) :
    Integrable (fun tx => (scalarProductJet a f n tx)^2) (activePriceMeasure T L) := by
  induction n generalizing a f with
  | zero => exact scalar_periodic_square_product_integrable T L (f 0) a (hs 0 le_rfl) ha.continuous
  | succ n ih =>
    have h₁ := scalarProductJet_integrable T L (partialY a) (smooth_partialY a ha) f n
      (fun k hk => hi k (by omega))
    have h₂ := scalarProductJet_integrable T L a ha (fun k => f (k+1)) n
      (fun k hk => hi (k+1) (by omega))
    exact integrable_square_add h₁.aestronglyMeasurable h₂.aestronglyMeasurable
      (ih _ (smooth_partialY a ha) f (fun k hk => hi k (by omega)) (fun k hk => hs k (by omega)))
      (ih a ha (fun k => f (k+1)) (fun k hk => hi (k+1) (by omega)) (fun k hk => hs (k+1) (by omega)))

theorem scalarProductJet_weak_derivative (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (f : ℕ → ℝ × ℝ → ℝ) (n : ℕ)
    (hd : ∀ k≤n, HasScalarPeriodicWeakDerivative T L (f k) (f (k+1))) :
    HasScalarPeriodicWeakDerivative T L (scalarProductJet a f n) (scalarProductJet a f (n+1)) := by
  induction n generalizing a f with
  | zero =>
    have h := scalar_periodic_weak_product T L (f 0) (f 1) a (hd 0 le_rfl) ha hp
    convert h using 1 <;> funext tx <;> simp only [scalarProductJet] <;> ring
  | succ n ih =>
    exact scalar_periodic_weak_add T L _ _ _ _
      (ih _ (smooth_partialY a ha) (partialY_spatial_periodic a ha L hp) f
        (fun k hk => hd k (by omega)))
      (ih a ha hp (fun k => f (k+1)) (fun k hk => hd (k+1) (by omega)))

/-- The remainder is in H1 using only the derivatives through order n.
In particular its derivative does NOT require the unknown (n+1)st density
derivative. This prevents circularity in the energy bootstrap. -/
theorem scalarLowerProductJet_regular (T L : ℝ) (a : ℝ × ℝ → ℝ)
    (ha : ContDiff ℝ ∞ a) (hp : ∀ t, Function.Periodic (fun x => a (t,x)) L)
    (f : ℕ → ℝ × ℝ → ℝ) (n : ℕ)
    (hi : ∀ k≤n, Integrable (f k) (activePriceMeasure T L))
    (hs : ∀ k≤n, Integrable (fun tx => (f k tx)^2) (activePriceMeasure T L))
    (hd : ∀ k<n, HasScalarPeriodicWeakDerivative T L (f k) (f (k+1))) :
    ∃ G : ℝ × ℝ → ℝ,
      HasScalarPeriodicWeakDerivative T L (scalarLowerProductJet a f n) G ∧
      Integrable (fun tx => (scalarLowerProductJet a f n tx)^2) (activePriceMeasure T L) ∧
      Integrable (fun tx => (G tx)^2) (activePriceMeasure T L) := by
  induction n generalizing a f with
  | zero =>
    refine ⟨fun _ => 0,⟨integrable_zero _ _ _,integrable_zero _ _ _,?_⟩,?_,?_⟩
    · intro φ; simp [scalarLowerProductJet]
    · simp only [scalarLowerProductJet,zero_pow (by decide : 2≠0)]; exact integrable_zero _ _ _
    · simp only [zero_pow (by decide : 2≠0)]; exact integrable_zero _ _ _
  | succ n ih =>
    obtain ⟨G,hG,hB2,hG2⟩ := ih a ha hp (fun k => f (k+1))
      (fun k hk => hi (k+1) (by omega)) (fun k hk => hs (k+1) (by omega))
      (fun k hk => hd (k+1) (by omega))
    have hP := scalarProductJet_weak_derivative T L (partialY a) (smooth_partialY a ha)
      (partialY_spatial_periodic a ha L hp) f n (fun k hk => hd k (by omega))
    have hP2 := scalarProductJet_square T L (partialY a) (smooth_partialY a ha) f n
      (fun k hk => hi k (by omega)) (fun k hk => hs k (by omega))
    have hD2 := scalarProductJet_square T L (partialY a) (smooth_partialY a ha) f (n+1) hi hs
    exact ⟨fun tx => scalarProductJet (partialY a) f (n+1) tx+G tx,
      scalar_periodic_weak_add T L _ _ _ _ hP hG,
      integrable_square_add hP.1.aestronglyMeasurable hG.1.aestronglyMeasurable hP2 hB2,
      integrable_square_add hP.2.1.aestronglyMeasurable hG.2.1.aestronglyMeasurable hD2 hG2⟩

end
end LSV
