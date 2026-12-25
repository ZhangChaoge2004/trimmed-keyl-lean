import Papers.TrimmedKeyl487.FirstColumnTail

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ} {ρ : CMatrix (Fin d)}

theorem heightMass (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (n : ℕ) (hk : 0 < K) :
    lossMass ρ n K 1 ≤ heightBase n K ^ K := by
  rcases le_total (heightBase n K) 1 with hb|hb
  · exact firstColumnTail hp ht hk hb
  · apply le_trans _ (one_le_pow₀ hb)
    rw [← lossMassTotal ht n K,lossMass,lossMass]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact fun a _ => memLoss.mpr (Nat.zero_le _)
    · exact fun a _ _ => (Complex.nonneg_iff.mp (physicalWeightNonneg a hp)).1

end
end TrimmedKeyl487
