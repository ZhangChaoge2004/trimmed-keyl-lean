import Papers.TrimmedKeyl487.RSKTimeInduction

namespace TrimmedKeyl487
open List
variable {α : Type}

def rskStandardize (w : List α) : List (α ×ₗ ℕ) := (w.zipIdx 1).map toLex

theorem rskStampLetters (w : List α) : (rskStandardize w).map rskLetter = w := by
  rw [rskStandardize,map_map]
  exact zipIdx_map_fst 1 w

theorem rskStampTime (w : List α) :
    (rskStandardize w).Pairwise (fun a b => (ofLex a).2 < (ofLex b).2) := by
  rw [rskStandardize,pairwise_map,pairwise_iff_getElem]
  intro i j hi hj hij
  simpa only [ofLex_toLex,getElem_zipIdx] using Nat.add_lt_add_left hij 1

theorem rskStampDistinct (w : List α) : (rskStandardize w).Nodup :=
  (rskStampTime w).imp (S:=fun a b => a ≠ b) fun h e =>
    (ne_of_lt h) (congrArg (fun a : α ×ₗ ℕ => (ofLex a).2) e)

end TrimmedKeyl487
