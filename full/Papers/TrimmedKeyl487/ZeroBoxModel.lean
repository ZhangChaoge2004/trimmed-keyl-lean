import Papers.TrimmedKeyl487.EmptyColumns
import Papers.TrimmedKeyl487.Protocol

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem zeroBoxModel (hz : ∑ i, (h i).val = 0) : Fintype.card (ModelIndex h) = 1 := by
  have he (i : Fin k) : (h i).val = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hz i (Finset.mem_univ _)
  have : Subsingleton (FlagIndices h) := by
    refine ⟨fun x y => funext fun i => funext fun j => ?_⟩
    exact False.elim (Nat.not_lt_zero j.val ((he i) ▸ j.isLt))
  have hb := (euclideanPart (flagSpan h)).finrank_le
  rw [finrank_euclideanSpace] at hb
  rw [Fintype.card_fin]
  exact le_antisymm (hb.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance))
    (modelDimPos _)

theorem zeroBoxProjector (hz : ∑ i, (h i).val = 0) (U : FlagUnitary d) :
    vecMulVec (unitFlag h U) (star (unitFlag h U)) = 1 := by
  have : Subsingleton (ModelIndex h) :=
    Fintype.card_le_one_iff_subsingleton.mp (zeroBoxModel h hz).le
  ext i j
  rw [Subsingleton.elim j i,one_apply_eq,vecMulVec_apply,mul_comm]
  have he := unitFlagLength h U
  rw [dotProduct,Finset.sum_eq_single i] at he
  · exact he
  · exact fun j _ hj => False.elim (hj (Subsingleton.elim _ _))
  · simp

end
end TrimmedKeyl487
