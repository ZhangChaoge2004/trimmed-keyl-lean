import Papers.TrimmedKeyl487.RSKPickRow

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPickTable {u : List (List α)} (h : rskColumns u)
    (p : RSKPack (k:=k) (rskLast (u.headD [])) w m) :
    RSKPack (fun _ : Fin k => ⊤) (rskWord u ++ w) (rskMass k u + m) := by
  induction u generalizing w m with
  | nil =>
    have he : (rskLast ([] : List α) : Fin k → WithTop α) = fun _ => ⊤ := by
      funext i
      simp [rskLast]
    change RSKPack (rskLast ([] : List α)) w m at p
    rw [he] at p
    simpa [rskWord,rskMass] using p
  | cons r u ih =>
    rw [rskColumns] at h
    have hr : RSKPack (k:=k) (rskLast r) w m := p
    have hp := ih h.2.2 (rskPickRow h.2.1 hr)
    rw [rskWord,append_assoc,show rskMass k (r :: u) = min k r.length + rskMass k u from rfl,
      Nat.add_comm (min k r.length),Nat.add_assoc]
    exact hp

end TrimmedKeyl487
