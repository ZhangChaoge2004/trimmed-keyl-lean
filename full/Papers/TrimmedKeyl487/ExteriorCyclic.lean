import Papers.TrimmedKeyl487.ExteriorUnit
import Papers.TrimmedKeyl487.SquareWeights

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}
variable (a : Diagram d n)

theorem exteriorOneDimensional (e : Slots (heights a) ≃ Fin n) (x : Word d n → ℂ) :
    WeightVector (rows a) x ∧ AlternatingColumns e x ↔ ∃! c : ℂ, x = c • exteriorUnit a e := by
  have hn : exteriorUnit a e ≠ 0 := by
    intro hz
    have h := exteriorLength a e
    rw [hz,dotProduct_zero] at h
    exact zero_ne_one h
  constructor
  · rintro ⟨hw,ha⟩
    obtain ⟨b,hb,_⟩ := exteriorWeightLine a e hw ha
    have hs : unitScale (heights a) ≠ 0 := by
      intro hz
      exact hn (by rw [exteriorCoordinates,hz,zero_smul])
    have he : x = (b / unitScale (heights a)) • exteriorUnit a e := by
      rw [exteriorCoordinates,smul_smul,div_mul_cancel₀ _ hs,hb]
    exact ⟨_,he,fun _ hc => (smul_left_injective ℂ hn) (hc.symm.trans he)⟩
  · rintro ⟨c,rfl,_⟩
    obtain ⟨hw,ha⟩ := exteriorHighest a e
    constructor
    · intro i
      rw [mulVec_smul,hw.1 i,smul_comm]
    · intro b i j hij
      rw [mulVec_smul,ha b i j hij,smul_neg]

theorem exteriorCyclic :
    LinearMap.range (directEmbedding a).mulVecLin = orbit (exteriorUnit a (diagramOrder a)) := by
  have hs : unitScale (heights a) ≠ 0 := by
    intro hz
    have h := exteriorLength a (diagramOrder a)
    rw [exteriorCoordinates,hz,zero_smul,dotProduct_zero] at h
    exact zero_ne_one h
  rw [directImage,exteriorCoordinates,orbitScale _ _ hs]
  rfl

end
end TrimmedKeyl487
