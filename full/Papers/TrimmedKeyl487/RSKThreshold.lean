import Papers.TrimmedKeyl487.RSKPick

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

def rskLast (r : List α) (i : Fin k) : WithTop α :=
  if h : i.val < r.length then ↑r[i.val] else ⊤

theorem rskCoverAt {r u : List α} (h : rskCover r u)
    (i : ℕ) (hr : i < r.length) (hu : i < u.length) : r[i] < u[i] := by
  induction r generalizing u i with
  | nil => simp at hr
  | cons a r ih =>
    cases u with
    | nil => simp at hu
    | cons b u =>
      rw [rskCover] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (Nat.lt_of_succ_lt_succ hr) (Nat.lt_of_succ_lt_succ hu)

theorem rskLastAbove {r u : List α} (h : rskCover r u) (i : Fin k) (hr : i.val < r.length) :
    (r[i.val] : WithTop α) < rskLast u i := by
  unfold rskLast
  split
  · exact WithTop.coe_lt_coe.mpr (rskCoverAt h _ _ _)
  · exact WithTop.coe_lt_top _

end TrimmedKeyl487
