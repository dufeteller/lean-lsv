import LSV.L1TimeZeroExtension

open MeasureTheory Set Filter
open scoped BigOperators Topology
set_option autoImplicit false
namespace LSV
noncomputable section

/-- A genuine bounded operator from temporal L1 into space-time L1. -/
def L1SpatialTensor (ν : Measure (ℝ × ℝ)) [SFinite ν] (b : ℝ × ℝ → ℝ) (hb : Integrable b ν)
    (u : Lp ℝ 1 (volume : Measure ℝ)) : Lp ℝ 1 ((volume : Measure ℝ).prod ν) :=
  ((L1.integrable_coeFn u).mul_prod hb).toL1 (fun w => u w.1*b w.2)

theorem L1SpatialTensor_distance (ν : Measure (ℝ × ℝ)) [SFinite ν]
    (b : ℝ × ℝ → ℝ) (hb : Integrable b ν) (u v : Lp ℝ 1 (volume : Measure ℝ)) :
    dist (L1SpatialTensor ν b hb u) (L1SpatialTensor ν b hb v)=
      dist u v*(∫ z, |b z| ∂ν) := by
  unfold L1SpatialTensor
  rw [actual_toL1_distance]
  have he (w : ℝ × (ℝ × ℝ)) : |u w.1*b w.2-v w.1*b w.2|=|u w.1-v w.1| *|b w.2| := by
    rw [← sub_mul,abs_mul]
  simp_rw [he]
  rw [integral_prod_mul (fun t : ℝ => |u t-v t|) (fun z : ℝ × ℝ => |b z|)]
  congr 1
  simpa only [Real.dist_eq] using (L1.dist_eq_integral_dist u v).symm

theorem L1SpatialTensor_uniformContinuous (ν : Measure (ℝ × ℝ)) [SFinite ν]
    (b : ℝ × ℝ → ℝ) (hb : Integrable b ν) : UniformContinuous (L1SpatialTensor ν b hb) := by
  let K : NNReal := ⟨∫ z, |b z| ∂ν,integral_nonneg (fun _ => abs_nonneg _)⟩
  have hl : LipschitzWith K (L1SpatialTensor ν b hb) := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [L1SpatialTensor_distance]
    dsimp [K]
    exact le_of_eq (mul_comm _ _)
  exact hl.uniformContinuous

/-- The tensor product keeps the representatives of the original scalar
moments. No independently chosen coefficient functions are inserted. -/
theorem L1SpatialTensor_representative (ν : Measure (ℝ × ℝ)) [SFinite ν]
    (b : ℝ × ℝ → ℝ) (hb : Integrable b ν) (u : Lp ℝ 1 (volume : Measure ℝ))
    (f : ℝ → ℝ) (hf : u =ᵐ[volume] f) :
    L1SpatialTensor ν b hb u =ᵐ[(volume : Measure ℝ).prod ν] (fun w => f w.1*b w.2) := by
  have hprod : ∀ᵐ w : ℝ × (ℝ × ℝ) ∂((volume : Measure ℝ).prod ν), u w.1=f w.1 := by
    exact Measure.quasiMeasurePreserving_fst.ae hf
  have he : (fun w : ℝ × (ℝ × ℝ) => u w.1*b w.2) =ᵐ[(volume : Measure ℝ).prod ν] (fun w => f w.1*b w.2) :=
    hprod.mono (fun w hw => congrArg (fun a => a*b w.2) hw)
  exact ((L1.integrable_coeFn u).mul_prod hb).coeFn_toL1.trans he
end
end LSV
