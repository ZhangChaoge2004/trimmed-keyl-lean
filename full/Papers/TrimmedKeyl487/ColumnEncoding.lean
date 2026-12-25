import Papers.TrimmedKeyl487.Cut

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

abbrev ColumnSide := Fin (k - rowAt h K) ⊕ Fin (rowAt h K)

def columnBits (p : ColumnSide h K × Fin k) : Bool := decide (cutOrder h K p.1 = p.2)

theorem columnBitRead (i : ColumnSide h K) (j : Fin k) :
    columnBits h K (i,j) = true ↔ cutOrder h K i = j := by simp [columnBits]

theorem columnBitLength : Fintype.card (ColumnSide h K × Fin k) = k^2 := by
  simp only [ColumnSide,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,
    Nat.sub_add_cancel (rowAtBound h K),sq]

end
end TrimmedKeyl487
