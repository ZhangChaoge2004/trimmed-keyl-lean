import Papers.TrimmedKeyl487.RSKMaximum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace TrimmedKeyl487
open List
variable {α : Type}

def rskHeight (t : List (List α)) (j : ℕ) := (t.filter (fun r => j < r.length)).length

theorem rskHeightCons (r : List α) (t : List (List α)) (j : ℕ) :
    rskHeight (r :: t) j = (if j < r.length then 1 else 0) + rskHeight t j := by
  by_cases h : j < r.length <;> simp [rskHeight,h,Nat.add_comm]

theorem rskRowColumns (k n : ℕ) :
    (∑ j ∈ Finset.range k, if j < n then 1 else 0) = min k n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    split <;> omega

end TrimmedKeyl487
