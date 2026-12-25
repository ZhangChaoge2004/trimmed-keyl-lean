import Papers.TrimmedKeyl487.RSKCover

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskBumpCover {x y : α} {r s : List α} (h : rskCover r s)
    (hy : (rskRow x r).1 = some y) :
    rskCover (rskRow x r).2 (rskRow y s).2 := by
  induction r generalizing s with
  | nil => simp [rskRow] at hy
  | cons a r ih =>
    by_cases ha : x < a
    · simp only [rskRow,ite_eq_left ha,Option.some.injEq] at hy
      subst y
      rw [rskRow,ite_eq_left ha]
      cases s with
      | nil => exact ⟨ha,rskCoverNil _⟩
      | cons b s =>
        rw [rskCover] at h
        rw [rskRow,ite_eq_left h.1]
        exact ⟨ha,h.2⟩
    · rw [rskRow,ite_eq_right ha] at hy ⊢
      have hy' : (rskRow x r).1 = some y := hy
      have hay := lt_of_le_of_lt (le_of_not_gt ha) (rskRowSome hy').1
      cases s with
      | nil => exact ⟨hay,rskCoverNil _⟩
      | cons b s =>
        rw [rskCover] at h
        by_cases hb : y < b
        · rw [rskRow,ite_eq_left hb]
          exact ⟨hay,rskRowCover x h.2⟩
        · rw [rskRow,ite_eq_right hb]
          exact ⟨h.1,ih h.2 hy'⟩

end TrimmedKeyl487
