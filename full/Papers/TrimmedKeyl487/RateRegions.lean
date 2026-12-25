import Papers.TrimmedKeyl487.RateBoundary

namespace TrimmedKeyl487
noncomputable section
variable {P r F : ℝ}

theorem precisionRegion (hr : 0 ≤ r) (hf : 0 ≤ F) (hp : 0 < P) :
    geometry r F P ≤ P ↔ r*F ≤ P ∨ F ≤ Real.sqrt P := by
  change min (rankCost r F P) (saturatedCost F P) ≤ P ↔ _
  rw [min_le_iff,rankLEPrecision hr hf hp,saturatedLEPrecision hf hp,Real.le_sqrt hf hp.le]

theorem rankRegion (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    P ≤ rankCost r F P ∧ rankCost r F P ≤ saturatedCost F P ↔
      P/F ≤ r ∧ r ≤ criticalRank F P := by
  rw [precisionLERank hr hf.le hp,rankLESaturated hr hf hp,div_le_iff₀ hf]

theorem saturatedRegion (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    P ≤ saturatedCost F P ∧ saturatedCost F P ≤ rankCost r F P ↔
      Real.sqrt P ≤ F ∧ criticalRank F P ≤ r := by
  rw [precisionLESaturated hf.le hp,saturatedLERank hr hf hp,Real.sqrt_le_iff]
  simp only [hf.le,true_and]

theorem rankTransition (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    (geometry r F P = rankCost r F P ↔ r ≤ criticalRank F P) ∧
    (geometry r F P = saturatedCost F P ↔ criticalRank F P ≤ r) ∧
    (rankCost r F P = saturatedCost F P ↔ r = criticalRank F P) := by
  have h1 := rankLESaturated hr hf hp
  have h2 := saturatedLERank hr hf hp
  exact ⟨min_eq_left_iff.trans h1,min_eq_right_iff.trans h2,
    by rw [le_antisymm_iff,h1,h2,← le_antisymm_iff]⟩

theorem regionCosts (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    let T := P + geometry r F P
    ((r*F ≤ P ∨ F ≤ Real.sqrt P) → P ≤ T ∧ T ≤ 2*P) ∧
    (P/F ≤ r ∧ r ≤ criticalRank F P → rankCost r F P ≤ T ∧ T ≤ 2*rankCost r F P) ∧
    (Real.sqrt P ≤ F ∧ criticalRank F P ≤ r →
      saturatedCost F P ≤ T ∧ T ≤ 2*saturatedCost F P) := by
  have hnn : 0 ≤ geometry r F P := by unfold geometry; positivity
  dsimp only
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · constructor <;> linarith [(precisionRegion hr hf.le hp).mpr h]
  · rw [(rankTransition hr hf hp).1.mpr h.2]
    constructor <;> linarith [((rankRegion hr hf hp).mpr h).1]
  · rw [(rankTransition hr hf hp).2.1.mpr h.2]
    constructor <;> linarith [((saturatedRegion hr hf hp).mpr h).1]

end
end TrimmedKeyl487
