import Papers.TrimmedKeyl487.RSKExponent

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskCountOfFn (x : Fin d) (f : Fin n → Fin d) :
    (ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ofFn_succ,count_cons,Fin.sum_univ_succ,ih]
    simp [Nat.add_comm]

theorem rskDiagonalCount (t : RSKImage a) (x i : Fin d) :
    rskExponent t 1 (x,i) = (rskLine t.val i.val).count x := by
  rw [rskDiagonalRows,← rskEntryList t i,rskCountOfFn,Finsupp.finsetSum_apply,
    Finset.sum_eq_single i]
  · simp [Finsupp.finsetSum_apply,Finsupp.single_apply]
  · intro j _ hj
    simp [Finsupp.finsetSum_apply,hj]
  · simp

end TrimmedKeyl487
