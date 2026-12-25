import Papers.TrimmedKeyl487.RSKPackKnuth
import Mathlib.Data.Fintype.Card

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPackLength (p : RSKPack s w m) : m ≤ w.length := by
  induction p with
  | nil => exact le_rfl
  | skip _ _ ih => exact Nat.le_succ_of_le ih
  | take _ _ _ ih => exact Nat.succ_le_succ ih

theorem rskPackSkip (u : List α) (p : RSKPack s w m) : RSKPack s (u ++ w) m := by
  induction u with
  | nil => exact p
  | cons x _ ih => exact .skip x ih

theorem rskPackSplit {u v : List α} (p : RSKPack s (u ++ v) m) :
    ∃ t : Fin k → WithTop α, ∃ a b, RSKPack s u a ∧ RSKPack t v b ∧ m = a+b := by
  induction u generalizing s m with
  | nil => exact ⟨s,0,m,.nil _,p,(Nat.zero_add _).symm⟩
  | cons x u ih =>
    rw [cons_append] at p
    cases p with
    | skip _ p =>
      obtain ⟨t,a,b,ha,hb,he⟩ := ih p
      exact ⟨t,a,b,.skip x ha,hb,he⟩
    | take i hx p =>
      obtain ⟨t,a,b,ha,hb,he⟩ := ih p
      exact ⟨t,a+1,b,.take i hx ha,hb,by omega⟩

end TrimmedKeyl487
