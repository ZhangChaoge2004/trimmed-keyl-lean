import Papers.TrimmedKeyl487.RSKFirstMove

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskSecondMove (hxy : x < y) (hyz : y ≤ z) :
    RSKPack s (y :: z :: x :: w) m ↔ RSKPack s (y :: x :: z :: w) m := by
  refine ⟨fun p => ?_,fun p => rskPackPrefix (u:=x :: z :: w) (v:=z :: x :: w) [y]
    (fun _ _ => rskPackAscending (le_trans hxy.le hyz)) p⟩
  cases p with
  | skip _ q =>
    cases q with
    | skip _ q =>
      cases q with
      | skip _ q => exact .skip y (.skip x (.skip z q))
      | take i hx q => exact .skip y (.take i hx (.skip z q))
    | take i hz q =>
      cases q with
      | skip _ q => exact .skip y (.skip x (.take i hz q))
      | take j hx q =>
        by_cases hij : i = j
        · subst j
          rw [update_idem] at q
          refine .take i (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hyz) hz)
            (.take i ?_ (.skip z ?_))
          · simpa using hxy
          · rw [update_idem]; exact q
        · rw [update_of_ne (Ne.symm hij)] at hx
          rw [update_comm hij] at q
          exact .skip y (.take j hx (.take i (by rw [update_of_ne hij]; exact hz) q))
  | take i hy q =>
    refine .take i hy (rskPackExchange q ?_)
    intro j n hz _ q'
    have hij : i ≠ j := by
      intro he
      subst j
      rw [update_self,WithTop.coe_lt_coe] at hz
      exact not_lt_of_ge hyz hz
    rw [update_of_ne hij.symm] at hz
    refine .take i ?_ (.take j ?_ ?_)
    · simpa using hxy
    · rw [update_of_ne hij.symm,update_of_ne hij.symm]; exact hz
    · rw [update_idem]
      rw [update_comm hij] at q'
      exact rskPackSwap hij.symm hyz q'

end TrimmedKeyl487
