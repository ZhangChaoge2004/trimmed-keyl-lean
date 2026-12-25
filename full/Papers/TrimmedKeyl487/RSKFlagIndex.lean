import Papers.TrimmedKeyl487.RSKCellEquiv

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

def rskFlagIndex (t : RSKImage a) : FlagIndices (heights a) :=
  fun b j => rskEntry t (rskCellEquiv a ⟨b,j⟩).1 (rskCellEquiv a ⟨b,j⟩).2

theorem rskFlagWeight (p : Fin d → ℝ) (t : RSKImage a) :
    (∏ b, ∏ j, p (rskFlagIndex t b j)) = rskTableWeight p t.val := by
  rw [rskEntryWeight]
  exact (Fintype.prod_sigma (fun s : Slots (heights a) =>
    p (rskFlagIndex t s.1 s.2))).symm.trans
      (((rskCellEquiv a).prod_comp (fun s => p (rskEntry t s.1 s.2))).trans (Fintype.prod_sigma _))

theorem rskFlagAdjacent (t : RSKImage a) (b : Fin n) (i j : Fin (heights a b).val)
    (h : i.val + 1 = j.val) : rskFlagIndex t b i < rskFlagIndex t b j := by
  have hlen (u : Fin (heights a b).val) : b.val < (rskLine t.val u.val).length := by
    let k := Fin.castLE (Nat.le_of_lt_succ (heights a b).isLt) u
    change b.val < (rskLine t.val k.val).length
    rw [rskImageLineLength]
    exact (rskBox a k b).mp u.isLt
  have hc : rskCover (rskLine t.val i.val) (rskLine t.val j.val) := by
    rw [← h]
    exact rskLineCover (rskImageColumns t) i.val
  exact rskCoverAt hc b.val (hlen i) (hlen j)

end TrimmedKeyl487
