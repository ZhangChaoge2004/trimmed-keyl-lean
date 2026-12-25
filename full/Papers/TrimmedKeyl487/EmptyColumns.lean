import Papers.TrimmedKeyl487.UnitFlag

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k K : ℕ} {h : Fin k → Fin (d+1)}

theorem emptyModel (hz : k = 0) : Fintype.card (ModelIndex h) = 1 := by
  have : Subsingleton (FlagIndices h) := by
    refine ⟨fun x y => funext fun i => ?_⟩
    have := i.isLt
    omega
  have hb := (euclideanPart (flagSpan h)).finrank_le
  rw [finrank_euclideanSpace] at hb
  rw [Fintype.card_fin]
  exact le_antisymm (hb.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance))
    (modelDimPos _)

theorem emptyUnitProjector (hz : k = 0) (U : FlagUnitary d) :
    vecMulVec (unitFlag h U) (star (unitFlag h U)) = 1 := by
  have : Subsingleton (ModelIndex h) :=
    Fintype.card_le_one_iff_subsingleton.mp (emptyModel (h:=h) hz).le
  ext i j
  rw [Subsingleton.elim j i,one_apply_eq,vecMulVec_apply,mul_comm]
  have he := unitFlagLength h U
  rw [dotProduct,Finset.sum_eq_single i] at he
  · exact he
  · exact fun j _ hj => False.elim (hj (Subsingleton.elim _ _))
  · simp

end
end TrimmedKeyl487
