import LSV.ActualEntropyVariationalConnection
import LSV.Classical.OriginalPeriodicExistence
import LSV.Classical.ActualEntropyTimeLimit
import LSV.Classical.ActualEntropyHTimeLimit

open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff
set_option autoImplicit false
namespace LSV
noncomputable section

namespace ClassicalSelectedFiniteDensitySequence
variable {g : ClassicalPeriodicScalarCurve} (S : ClassicalSelectedFiniteDensitySequence g)

/-- The actual entropy convergence premise is eliminated. Only the still-open
source and variational-dissipation instantiations remain explicit here. -/
theorem selected_variational_limit_with_identified_entropy {Φ : Type*} [Nonempty Φ]
    (hg : g.SmoothFactorTimeProfile) (L : S.StrongDensityLimit)
    (φ : scalarCompactTests) (hs : tsupport (φ : ℝ → ℝ) ⊆ Ioo 0 g.T)
    (hp : ∀ t, 0≤φ t) (G : ℝ) (Qn : ℕ → Φ → ℝ) (Q : Φ → ℝ)
    (hG : Tendsto (fun n => ∫ t, φ t*S.entropySource (L.index n) t) atTop (𝓝 G))
    (hQ : ∀ ψ, Tendsto (fun n => Qn n ψ) atTop (𝓝 (Q ψ)))
    (hdual : ∀ n ψ, Qn n ψ≤∫ t, φ t*S.entropyDissipation (L.index n) t) :
    -(∫ t, deriv (φ : ℝ → ℝ) t*S.limitConditionalEntropy L t)+
      ((1-g.rhoStar)/8)*sSup (Set.range Q)≤G :=
  S.selected_entropy_variational_test_limit hg L φ hs hp _ G Qn Q
    (S.actual_entropy_time_test_limit L φ hs) hG hQ hdual
end ClassicalSelectedFiniteDensitySequence

end
end LSV
