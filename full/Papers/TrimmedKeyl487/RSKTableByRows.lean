import Papers.TrimmedKeyl487.RSKEntry

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskTableByRows (p : Fin d → ℝ) (t : List (List (Fin d))) (m : ℕ) (ht : t.length ≤ m) :
    rskTableWeight p t = ∏ i : Fin m, ((rskLine t i.val).map p).prod := by
  induction m generalizing t with
  | zero =>
    have he : t = [] := length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht)
    simp [he,rskTableWeight,rskWord]
  | succ m ih =>
    cases t with
    | nil => simp [rskTableWeight,rskWord,rskLine]
    | cons r t =>
      rw [Fin.prod_univ_succ]
      have he : rskTableWeight p (r :: t) = (r.map p).prod * rskTableWeight p t := by
        rw [rskTableWeight,rskWord,map_append,prod_append,mul_comm]
        rfl
      rw [he,ih t (Nat.le_of_succ_le_succ ht)]
      rfl

end TrimmedKeyl487
