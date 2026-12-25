import Papers.TrimmedKeyl487.FirstColumnFiber

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ} {ρ : CMatrix (Fin d)}

theorem firstColumnTail (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hk : 0 < K) (hb : heightBase n K ≤ 1) :
    lossMass ρ n K 1 ≤ heightBase n K ^ K := by
  let g := fun a : Diagram d n => columnHeight (rows a) - K
  have hm (a) (ha : a ∈ lossSet d n K 1) : K < columnHeight (rows a) :=
    (lossPositiveIff a K).mp (memLoss.mp ha)
  have hs : ∀ a ∈ lossSet d n K 1, g a ∈ Finset.Ico 1 (n+1) := by
    intro a ha
    have hu := columnLe a
    have hl := hm a ha
    unfold g
    rw [Finset.mem_Ico]
    omega
  rw [lossMass,← Finset.sum_fiberwise_of_maps_to (g:=g) hs]
  calc
    _ ≤ ∑ j ∈ Finset.Ico 1 (n+1), heightBase n K ^ K * (1/2:ℝ)^j := by
      apply Finset.sum_le_sum
      intro j _
      apply le_trans _ (heightGeometric hk hb j)
      apply firstColumnFiber hp ht
      intro a ha
      obtain ⟨ha,he⟩ := Finset.mem_filter.mp ha
      have hl := hm a ha
      unfold g at he
      omega
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (pow_nonneg (heightBaseNonneg _ _) _) (heightSum n)

end
end TrimmedKeyl487
