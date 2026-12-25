import Papers.TrimmedKeyl487.RSKRowBound

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

def rskMass {β : Type} (a : ℕ) (u : List (List β)) :=
  (u.map (fun r => min a r.length)).sum

theorem rskReadBound {u : List (List α)} (ho : rskOrdered u)
    (p : RSKPack s (rskWord u) m) : m ≤ rskMass k u := by
  induction u generalizing m with
  | nil => exact rskPackLength p
  | cons r u ih =>
    obtain ⟨hr,ho⟩ := forall_mem_cons.mp ho
    rw [rskWord] at p
    obtain ⟨t,a,b,ha,hb,he⟩ := rskPackSplit p
    rw [he,Nat.add_comm]
    exact Nat.add_le_add (rskRowBound hb hr) (ih ho ha)

theorem rskPackBound (p : RSKPack s w m) : m ≤ rskMass k (rskTable w) :=
  rskReadBound (rskTableOrder w) (rskPackRead.mp p)

end TrimmedKeyl487
