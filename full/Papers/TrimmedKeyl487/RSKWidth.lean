import Papers.TrimmedKeyl487.RSKInsertRestore

namespace TrimmedKeyl487
open List
variable {α : Type}

def rskWidth : List (List α) → ℕ → ℕ
  | [], _ => 0
  | r :: _, 0 => r.length
  | _ :: t, i+1 => rskWidth t i

theorem rskWidthZero (t : List (List α)) : rskWidth t 0 = (t.headD []).length := by
  cases t <;> rfl

theorem rskWidthBound (t : List (List α)) (i : ℕ) : rskWidth t i ≤ (rskWord t).length := by
  induction t generalizing i with
  | nil => exact le_refl _
  | cons r t ih =>
    rw [rskWord,length_append]
    cases i with
    | zero => exact Nat.le_add_left _ _
    | succ i => exact (ih i).trans (Nat.le_add_right _ _)

variable [LinearOrder α]

theorem rskWidthHead {t : List (List α)} (ht : rskColumns t) (i : ℕ) :
    rskWidth t i ≤ (t.headD []).length := by
  induction t generalizing i with
  | nil => exact le_refl _
  | cons r t ih =>
    rw [rskColumns] at ht
    cases i with
    | zero => exact le_refl _
    | succ i => exact (ih ht.2.2 i).trans (rskCoverLength ht.2.1)

end TrimmedKeyl487
