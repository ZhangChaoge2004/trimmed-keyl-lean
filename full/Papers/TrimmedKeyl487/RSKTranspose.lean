import Papers.TrimmedKeyl487.RSKWidth

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskTranspose {t : List (List α)} (ht : rskColumns t) (i j : ℕ) :
    i < rskHeight t j ↔ j < rskWidth t i := by
  induction t generalizing i with
  | nil => simp [rskHeight,rskWidth]
  | cons r t ih =>
    rw [rskColumns] at ht
    rw [rskHeightCons]
    by_cases h : j < r.length
    · rw [ite_eq_left h,add_comm 1]
      cases i with
      | zero => simp [rskWidth,h]
      | succ i => exact Nat.succ_lt_succ_iff.trans (ih ht.2.2 i)
    · have hw (k : ℕ) : rskWidth t k ≤ j :=
        (rskWidthHead ht.2.2 k).trans ((rskCoverLength ht.2.1).trans (le_of_not_gt h))
      have he : rskHeight t j = 0 := Nat.eq_zero_of_not_pos
        (fun hi => (not_lt_of_ge (hw 0)) ((ih ht.2.2 0).mp hi))
      rw [ite_eq_right h,he,zero_add]
      cases i with
      | zero => simp [rskWidth,h]
      | succ i => simp [rskWidth,not_lt_of_ge (hw i)]

end TrimmedKeyl487
