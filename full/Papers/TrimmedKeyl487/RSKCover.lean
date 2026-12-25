import Papers.TrimmedKeyl487.RSKDescending

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

def rskCover : List α → List α → Prop
  | _, [] => True
  | [], _ :: _ => False
  | a :: r, b :: s => a < b ∧ rskCover r s

theorem rskCoverNil (r : List α) : rskCover r [] := by cases r <;> trivial

theorem rskRowNonempty (x : α) (r : List α) : (rskRow x r).2 ≠ [] := by
  cases r with
  | nil => simp [rskRow]
  | cons a r => by_cases h : x < a <;> simp [rskRow,h]

theorem rskCoverLength {r s : List α} (h : rskCover r s) : s.length ≤ r.length := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [rskCover]
  | cons a r ih =>
    cases s with
    | nil => simp
    | cons b s =>
      rw [rskCover] at h
      exact Nat.succ_le_succ (ih h.2)

theorem rskRowCover (x : α) {r s : List α} (h : rskCover r s) :
    rskCover (rskRow x r).2 s := by
  induction r generalizing s with
  | nil => cases s <;> simp_all [rskCover,rskRow]
  | cons a r ih =>
    cases s with
    | nil => exact rskCoverNil _
    | cons b s =>
      rw [rskCover] at h
      by_cases ha : x < a
      · rw [rskRow,ite_eq_left ha]
        exact ⟨lt_trans ha h.1,h.2⟩
      · rw [rskRow,ite_eq_right ha]
        exact ⟨h.1,ih h.2⟩

end TrimmedKeyl487
