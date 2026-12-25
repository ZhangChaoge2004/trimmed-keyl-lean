import Papers.TrimmedKeyl487.RSKMassBound

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskLine {β : Type} : List (List β) → ℕ → List β
  | [], _ => []
  | r :: _, 0 => r
  | _ :: t, i+1 => rskLine t i

theorem rskLineLength {β : Type} (t : List (List β)) (i : ℕ) :
    (rskLine t i).length = rskWidth t i := by
  induction t generalizing i with
  | nil => rfl
  | cons r t ih => cases i with
    | zero => rfl
    | succ i => exact ih i

theorem rskLineOrder {t : List (List α)} (ho : rskOrdered t) (i : ℕ) :
    (rskLine t i).Pairwise (· ≤ ·) := by
  induction t generalizing i with
  | nil => simp [rskLine]
  | cons r t ih =>
    cases i with
    | zero => exact (forall_mem_cons.mp ho).1
    | succ i => exact ih (forall_mem_cons.mp ho).2 i

theorem rskLineCover {t : List (List α)} (ht : rskColumns t) (i : ℕ) :
    rskCover (rskLine t i) (rskLine t (i+1)) := by
  induction t generalizing i with
  | nil => trivial
  | cons r t ih =>
    rw [rskColumns] at ht
    cases i with
    | zero => cases t <;> exact ht.2.1
    | succ i => exact ih ht.2.2 i

end TrimmedKeyl487
