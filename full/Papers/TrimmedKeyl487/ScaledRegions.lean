import Papers.TrimmedKeyl487.ScaledGeometry

namespace TrimmedKeyl487
noncomputable section
variable {K P r F : ℝ}

def costRegion (K r F P X : ℝ) : Prop :=
  (X = P ∧ (r*F ≤ K*P ∨ F ≤ K*Real.sqrt P)) ∨
  (X = rankCost r F P ∧ P/F ≤ K*r ∧ r ≤ K*criticalRank F P) ∨
  (X = saturatedCost F P ∧ Real.sqrt P ≤ K*F ∧ criticalRank F P ≤ K*r)

theorem scaledRegion {X : ℝ} (hk : 1 ≤ K) (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P)
    (h : costRegion K r F P X) :
    X ≤ K * (P + geometry r F P) ∧ P + geometry r F P ≤ (K+1)*X := by
  rcases h with ⟨rfl,h1⟩|⟨rfl,h2⟩|⟨rfl,h3⟩
  · exact scaledPrecision hk hr hf.le hp h1
  · exact scaledRank hk hr hf hp h2
  exact scaledSaturated hk hr hf hp h3

theorem regionCovers (hk : 1 ≤ K) (hr : 0 ≤ r) (hf : 0 < F) (hp : 0 < P) :
    ∃ X, costRegion K r F P X := by
  have hu : 0 ≤ criticalRank F P := by unfold criticalRank; positivity
  by_cases h1 : r*F ≤ K*P ∨ F ≤ K*Real.sqrt P
  · exact ⟨P,Or.inl ⟨rfl,h1⟩⟩
  push Not at h1
  rcases le_total r (criticalRank F P) with h2|h2
  · refine ⟨rankCost r F P,Or.inr (Or.inl ⟨rfl,?_,h2.trans (le_mul_of_one_le_left hu hk)⟩)⟩
    exact ((div_le_iff₀ hf).mpr ((le_mul_of_one_le_left hp.le hk).trans h1.1.le)).trans
      (le_mul_of_one_le_left hr hk)
  exact ⟨saturatedCost F P,Or.inr (Or.inr ⟨rfl,
    (le_mul_of_one_le_left (Real.sqrt_nonneg _) hk).trans
      (h1.2.le.trans (le_mul_of_one_le_left hf.le hk)),h2.trans (le_mul_of_one_le_left hr hk)⟩)⟩

end
end TrimmedKeyl487
