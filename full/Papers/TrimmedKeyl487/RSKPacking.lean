import Papers.TrimmedKeyl487.RSKReading
import Mathlib.Order.WithBot
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Equiv.Basic

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k : ℕ}

inductive RSKPack : (Fin k → WithTop α) → List α → ℕ → Prop
  | nil (s) : RSKPack s [] 0
  | skip {s w m} (x : α) (h : RSKPack s w m) : RSKPack s (x :: w) m
  | take {s w m} {x : α} (i : Fin k) (hx : (x : WithTop α) < s i)
      (h : RSKPack (update s i x) w m) : RSKPack s (x :: w) (m+1)

variable {m : ℕ} {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPackMono (e : Fin k ≃ Fin k) (hs : ∀ i, s i ≤ t (e i))
    (p : RSKPack s w m) : RSKPack t w m := by
  induction p generalizing t with
  | nil => exact .nil _
  | skip a _ ih => exact .skip a (ih hs)
  | take i hx _ ih =>
    refine .take (e i) (lt_of_lt_of_le hx (hs i)) (ih ?_)
    intro j
    by_cases h : j = i
    · subst j; simp
    · rw [update_of_ne h,update_of_ne (e.injective.ne h)]
      exact hs j

theorem rskPackRaise (i : Fin k) (hxy : x ≤ y) (p : RSKPack (update s i x) w m) :
    RSKPack (update s i y) w m := by
  refine rskPackMono (Equiv.refl _) (fun j => ?_) p
  by_cases h : j = i
  · subst j; simpa using hxy
  · simp [h]

end TrimmedKeyl487
