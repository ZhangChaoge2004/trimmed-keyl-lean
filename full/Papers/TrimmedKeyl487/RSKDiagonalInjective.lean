import Papers.TrimmedKeyl487.RSKDiagonalCount

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskDiagonalInjective (a : Diagram d n) :
    Function.Injective (fun t : RSKImage a => rskExponent t 1) := by
  intro t u he
  change rskExponent t 1 = rskExponent u 1 at he
  apply rskImageExt
  intro i
  have h : (rskLine t.val i.val).Perm (rskLine u.val i.val) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [← rskDiagonalCount,← rskDiagonalCount,he]
  exact h.eq_of_pairwise' (rskLineOrder (rskImageOrdered t) i.val)
    (rskLineOrder (rskImageOrdered u) i.val)

end TrimmedKeyl487
