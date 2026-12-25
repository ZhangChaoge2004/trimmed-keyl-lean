import Papers.TrimmedKeyl487.RSKAttain
import Mathlib.Order.Bounds.Defs

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskMaximum (k : ℕ) (w : List α) :
    IsGreatest {n | RSKPack (fun _ : Fin k => ⊤) w n} (rskMass k (rskTable w)) :=
  ⟨rskAttain k w,fun _ hx => rskPackBound hx⟩

end TrimmedKeyl487
