import Papers.TrimmedKeyl487.RSKExchange

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPackAscending (hxy : x ≤ y) (p : RSKPack s (x :: y :: w) m) :
    RSKPack s (y :: x :: w) m :=
  rskPackExchange p (fun _ _ _ h _ => (not_lt_of_ge hxy h).elim)

theorem rskPackPrefix (p : List α) {u v : List α}
    (h : ∀ (t : Fin k → WithTop α) n, RSKPack t u n → RSKPack t v n)
    (hp : RSKPack s (p ++ u) m) : RSKPack s (p ++ v) m := by
  induction p generalizing s m with
  | nil => exact h _ _ hp
  | cons a p ih =>
    rw [cons_append] at hp ⊢
    cases hp with
    | skip _ q => exact .skip a (ih q)
    | take i ha q => exact .take i ha (ih q)

end TrimmedKeyl487
