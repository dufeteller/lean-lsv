import LSV.PlanarKilledOccupation
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace LSV
noncomputable section

/-- Integration along the same surviving paths works for all coefficients
integrable against their killed occupation, including unbounded ones. -/
theorem planarKilledOccupation_integrable_path_pairing (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable F (planarKilledOccupation T hT P R t)) :
    let G := fun (s : ℝ) (f : C(Icc (0:ℝ) T,ℝ×ℝ)) =>
      {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
        (fun g=>F (s,g (scalarTimeClamp T hT s))) f
    (∀ᵐf ∂(P:Measure _),IntegrableOn (fun s=>G s f) (Ioc (0:ℝ) t.1)) ∧
    Integrable (fun f=>∫s in Ioc (0:ℝ) t.1,G s f) (P:Measure _) ∧
    (∫w,F w ∂planarKilledOccupation T hT P R t) =
      ∫f,(∫s in Ioc (0:ℝ) t.1,G s f) ∂(P:Measure _) := by
  let E := {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}
  let μ : Measure (ℝ×C(Icc (0:ℝ) T,ℝ×ℝ)) :=
    (volume.restrict (Ioc (0:ℝ) t.1)).prod (P:Measure C(Icc (0:ℝ) T,ℝ×ℝ))
  let ev := fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) => (w.1,w.2 (scalarTimeClamp T hT w.1))
  have hev : Measurable ev := by dsimp [ev]; fun_prop
  have hE : MeasurableSet E := planarPathAlive_clamp_measurableSet T hT R
  have hmap : planarKilledOccupation T hT P R t = (μ.restrict E).map ev := rfl
  have hGr : Integrable (F ∘ ev) (μ.restrict E) :=
    (integrable_map_measure hF.aestronglyMeasurable hev.aemeasurable).mp (hmap ▸ hi)
  have hGi : Integrable (E.indicator (F ∘ ev)) μ := (integrable_indicator_iff hE).mpr hGr
  refine ⟨?_,?_,?_⟩
  · exact hGi.prod_left_ae
  · exact hGi.integral_prod_right
  · rw [hmap,integral_map_of_stronglyMeasurable hev hF.stronglyMeasurable]
    change (∫w,(F ∘ ev) w ∂μ.restrict E)=_
    rw [←integral_indicator hE,integral_prod_symm _ hGi]
    rfl

/-- Expected integrals up to the capped exit for actual integrable coefficients. -/
theorem planarKilledOccupation_integrable_primitive (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ) (t : Icc (0:ℝ) T)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F)
    (hi : Integrable F (planarKilledOccupation T hT P R t)) :
    Integrable (fun f=>planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f)
      (P:Measure _) ∧
    (∫w,F w ∂planarKilledOccupation T hT P R t)=
      ∫f,planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f ∂(P:Measure _) := by
  obtain ⟨_,hgi,he⟩ := planarKilledOccupation_integrable_path_pairing T hT P R t F hF hi
  exact ⟨hgi.congr (ae_of_all _ (planarKilledOccupation_path_primitive T hT R t F)),
    he.trans (integral_congr_ae (ae_of_all _ (planarKilledOccupation_path_primitive T hT R t F)))⟩

/-- The terminal stopped integral is Borel even for unbounded Borel
coefficients. No continuity of the exit-time map is required. -/
theorem planarKilledPrimitive_terminal_measurable (T : ℝ) (hT : 0≤T) (R : ℝ)
    (F : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) :
    Measurable (fun f : C(Icc (0:ℝ) T,ℝ×ℝ) =>
      planarPathCoefficientIntegral F T hT (planarPathExit T hT R f) f) := by
  let E := {w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) | PlanarPathAlive R (scalarTimeClamp T hT w.1) w.2}
  let G := E.indicator (fun w : ℝ×C(Icc (0:ℝ) T,ℝ×ℝ) =>
    F (w.1,w.2 (scalarTimeClamp T hT w.1)))
  have hG : Measurable G :=
    (hF.comp (measurable_fst.prodMk (by fun_prop))).indicator
      (planarPathAlive_clamp_measurableSet T hT R)
  have hm := (hG.stronglyMeasurable.integral_prod_left'
    (μ:=volume.restrict (Ioc (0:ℝ) T))).measurable
  let tT : Icc (0:ℝ) T := ⟨T,hT,le_rfl⟩
  have he : (fun f : C(Icc (0:ℝ) T,ℝ×ℝ) => ∫s in Ioc (0:ℝ) T,G (s,f)) =
      (fun f => planarPathCoefficientIntegral F T hT (planarPathExit T hT R f) f) := by
    funext f
    calc
      _ = ∫s in Ioc (0:ℝ) T,
          {g | PlanarPathAlive R (scalarTimeClamp T hT s) g}.indicator
            (fun g=>F (s,g (scalarTimeClamp T hT s))) f := by
        apply integral_congr_ae
        exact ae_of_all _ (fun s => by by_cases ha : PlanarPathAlive R (scalarTimeClamp T hT s) f <;>
          simp [G,E,ha])
      _ = _ := by
        have h := planarKilledOccupation_path_primitive T hT R tT F f
        rw [min_eq_right (show (planarPathExit T hT R f:ℝ)≤(tT:ℝ) from
          (planarPathExit T hT R f).2.2)] at h
        exact h
  exact he ▸ hm

/-- A bounded part and a nonnegative integrable error control every
increment of the stopped primitive, on a single full-measure event. -/
theorem planarKilledPrimitive_increment_le (T : ℝ) (hT : 0≤T)
    (P : ProbabilityMeasure C(Icc (0:ℝ) T,ℝ×ℝ)) (R : ℝ)
    (F E : ℝ×(ℝ×ℝ)→ℝ) (hF : Measurable F) (hE : Measurable E) (K : ℝ) (hK : 0≤K)
    (hE0 : ∀w,0≤E w) (hFE : ∀w,|F w|≤K+E w)
    (hi : Integrable E (planarKilledOccupation T hT P R ⟨T,hT,le_rfl⟩)) :
    ∀ᵐf ∂(P:Measure _),∀s t : Icc (0:ℝ) T,s≤t →
      |planarPathCoefficientIntegral F T hT (min t (planarPathExit T hT R f)) f-
       planarPathCoefficientIntegral F T hT (min s (planarPathExit T hT R f)) f| ≤
      K*(t.1-s.1)+planarPathCoefficientIntegral E T hT (planarPathExit T hT R f) f := by
  let tT : Icc (0:ℝ) T := ⟨T,hT,le_rfl⟩
  let μ := planarKilledOccupation T hT P R tT
  have hFi : Integrable F μ := ((integrable_const K).add hi).mono' hF.aestronglyMeasurable
    (ae_of_all _ (fun w=>by rw [Real.norm_eq_abs]; exact hFE w))
  filter_upwards [(planarKilledOccupation_integrable_path_pairing T hT P R tT F hF hFi).1,
    (planarKilledOccupation_integrable_path_pairing T hT P R tT E hE hi).1] with f hf he
  let G (c : ℝ×(ℝ×ℝ)→ℝ) (u : ℝ) :=
    {g | PlanarPathAlive R (scalarTimeClamp T hT u) g}.indicator
      (fun g=>c (u,g (scalarTimeClamp T hT u))) f
  have hf' : IntegrableOn (G F) (Ioc (0:ℝ) T) := hf
  have he' : IntegrableOn (G E) (Ioc (0:ℝ) T) := he
  intro s t hst
  have hsub : Ioc (0:ℝ) s.1 ⊆ Ioc 0 t.1 := Ioc_subset_Ioc_right hst
  have hsets : Ioc (0:ℝ) t.1 \ Ioc 0 s.1 = Ioc s.1 t.1 := by
    ext u
    constructor
    · rintro ⟨hu,hn⟩
      exact ⟨lt_of_not_ge (fun h=>hn ⟨hu.1,h⟩),hu.2⟩
    · intro hu
      exact ⟨⟨s.2.1.trans_lt hu.1,hu.2⟩,fun hs=>hu.1.not_ge hs.2⟩
  have hI (u : Icc (0:ℝ) T) :
      (∫a in Ioc (0:ℝ) u.1,G F a)=
        planarPathCoefficientIntegral F T hT (min u (planarPathExit T hT R f)) f :=
    planarKilledOccupation_path_primitive T hT R u F f
  have hET : (∫a in Ioc (0:ℝ) T,G E a)=
      planarPathCoefficientIntegral E T hT (planarPathExit T hT R f) f := by
    have h := planarKilledOccupation_path_primitive T hT R tT E f
    rw [min_eq_right (show (planarPathExit T hT R f:ℝ)≤(tT:ℝ) from
      (planarPathExit T hT R f).2.2)] at h
    exact h
  have hdiff := setIntegral_sdiff measurableSet_Ioc
    (hf'.mono_set (Ioc_subset_Ioc_right t.2.2)) hsub
  rw [hsets] at hdiff
  rw [←hI s,←hI t,←hdiff,←hET]
  have hEt : IntegrableOn (G E) (Ioc (s:ℝ) t.1) :=
    he'.mono_set (Ioc_subset_Ioc s.2.1 t.2.2)
  have hFt : IntegrableOn (G F) (Ioc (s:ℝ) t.1) :=
    hf'.mono_set (Ioc_subset_Ioc s.2.1 t.2.2)
  have hnonneg (u : ℝ) : 0≤G E u := by
    by_cases hu : PlanarPathAlive R (scalarTimeClamp T hT u) f <;>
      simp [G,hu,hE0]
  have hb (u : ℝ) : |G F u|≤K+G E u := by
    by_cases hu : PlanarPathAlive R (scalarTimeClamp T hT u) f
    · simpa [G,hu] using hFE (u,f (scalarTimeClamp T hT u))
    · simpa [G,hu] using hK
  calc
    _ ≤ ∫u in Ioc (s:ℝ) t.1,|G F u| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ:=volume.restrict (Ioc (s:ℝ) t.1)) (G F))
    _ ≤ ∫u in Ioc (s:ℝ) t.1,(K+G E u) := integral_mono hFt.abs ((integrable_const K).add hEt) hb
    _ = K*(t.1-s.1)+(∫u in Ioc (s:ℝ) t.1,G E u) := by
      rw [integral_add (integrable_const K) hEt,integral_const]
      simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hst),mul_comm]
    _ ≤ _ := by
      apply add_le_add_right
      exact integral_mono_measure (Measure.restrict_mono (Ioc_subset_Ioc s.2.1 t.2.2) le_rfl)
        (ae_of_all _ hnonneg) he'

end
end LSV
