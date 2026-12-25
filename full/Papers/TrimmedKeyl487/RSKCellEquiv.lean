import Papers.TrimmedKeyl487.RSKEntryWeight

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

abbrev RSKCells (a : Diagram d n) := Σ i, Fin (rows a i)

theorem rskBox (a : Diagram d n) (i : Fin d) (b : Fin n) :
    i.val < (heights a b).val ↔ b.val < rows a i :=
  columnBox (rows a) (rowsAntitone a) i b

def rskCellEquiv (a : Diagram d n) : Slots (heights a) ≃ RSKCells a where
  toFun s :=
    let i := Fin.castLE (Nat.le_of_lt_succ (heights a s.1).isLt) s.2
    ⟨i,⟨s.1.val,(rskBox a i s.1).mp s.2.isLt⟩⟩
  invFun s :=
    let b : Fin n := ⟨s.2.val,lt_of_lt_of_le s.2.isLt (Nat.le_of_lt_succ (boundedRows a s.1).isLt)⟩
    ⟨b,⟨s.1.val,(rskBox a s.1 b).mpr s.2.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem rskCellSum {M : Type} [AddCommMonoid M] (a : Diagram d n)
    (f : (i : Fin d) → Fin (rows a i) → M) :
    (∑ b, ∑ j, f (rskCellEquiv a ⟨b,j⟩).1 (rskCellEquiv a ⟨b,j⟩).2) =
      ∑ i, ∑ b, f i b := by
  exact (Fintype.sum_sigma (fun s : Slots (heights a) =>
    f (rskCellEquiv a s).1 (rskCellEquiv a s).2)).symm.trans
      (((rskCellEquiv a).sum_comp (fun s => f s.1 s.2)).trans (Fintype.sum_sigma _))

end TrimmedKeyl487
