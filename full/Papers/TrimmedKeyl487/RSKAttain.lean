import Papers.TrimmedKeyl487.RSKPickTable

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskAttain (k : ℕ) (w : List α) :
    RSKPack (fun _ : Fin k => ⊤) w (rskMass k (rskTable w)) := by
  apply rskPackRead.mpr
  simpa using rskPickTable (k:=k) (rskTableColumns w) (.nil _)

end TrimmedKeyl487
