import Papers.TrimmedKeyl487.ExteriorWeightLine
import Papers.TrimmedKeyl487.UnitFlag

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}
variable (a : Diagram d n) (e : Slots (heights a) ≃ Fin n)

def exteriorUnit := modelEmbedding (heights a) e *ᵥ unitFlag (heights a) 1

theorem exteriorCoordinates :
    exteriorUnit a e = unitScale (heights a) • wordFlag (heights a) e 1 := by
  let h := heights a
  change ((modelBasis h *ᵥ unitFlag h 1) ∘ flagEquiv h e) = _
  have hh : modelBasis h *ᵥ unitFlag h 1 = unitScale h • flagAmplitude h 1 := by
    change modelBasis h *ᵥ (unitScale h • ((modelBasis h)ᴴ *ᵥ flagAmplitude h 1)) = _
    rw [mulVec_smul,mulVec_mulVec,flagResolution]
  rw [hh]
  rfl

theorem exteriorLength : star (exteriorUnit a e) ⬝ᵥ exteriorUnit a e = 1 := by
  rw [exteriorUnit,star_mulVec,← dotProduct_mulVec,mulVec_mulVec,modelIso,one_mulVec,
    unitFlagLength]

theorem exteriorHighest : Highest (rows a) (exteriorUnit a e) ∧
    AlternatingColumns e (exteriorUnit a e) := by
  have h := wordFlagHighest (heights a) e
  rw [heightsRows] at h
  rw [exteriorCoordinates]
  refine ⟨⟨fun i => ?_,fun i j hij => ?_⟩,fun b i j hij => ?_⟩
  · rw [mulVec_smul,h.1 i,smul_comm]
  · rw [mulVec_smul,h.2 i j hij,smul_zero]
  · rw [mulVec_smul,flagAlternating e 1 b i j hij,smul_neg]

end
end TrimmedKeyl487
