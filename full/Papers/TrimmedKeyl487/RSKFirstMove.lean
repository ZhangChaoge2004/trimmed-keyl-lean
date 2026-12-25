import Papers.TrimmedKeyl487.RSKInterchange

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskFirstMove (hxy : x ≤ y) (hyz : y < z) :
    RSKPack s (x :: z :: y :: w) m ↔ RSKPack s (z :: x :: y :: w) m := by
  refine ⟨rskPackAscending (hxy.trans hyz.le),fun p => rskPackExchange p ?_⟩
  intro i n hz _ q
  cases q with
  | skip _ q =>
    refine .skip x (.take i hz (.take i ?_ ?_))
    · simpa using hyz
    · rw [update_idem]
      exact rskPackRaise i hxy q
  | take j hy q =>
    have hij : i ≠ j := by
      intro he
      subst j
      rw [update_self,WithTop.coe_lt_coe] at hy
      exact (not_lt_of_ge hxy) hy
    rw [update_of_ne hij.symm] at hy
    refine .take j (lt_of_le_of_lt (WithTop.coe_le_coe.mpr hxy) hy)
      (.take i ?_ (.take i ?_ ?_))
    · rw [update_of_ne hij]; exact hz
    · simpa using hyz
    · rw [update_idem]
      exact rskPackSwap hij le_rfl q

end TrimmedKeyl487
