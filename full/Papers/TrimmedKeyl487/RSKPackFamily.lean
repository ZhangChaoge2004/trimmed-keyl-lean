import Papers.TrimmedKeyl487.RSKPush

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

theorem rskPackFamily (ho : u.Pairwise (· < ·)) (p : RSKPack s (u.map f) m) :
    ∃ S, RSKFamily f s u S ∧ rskSize S = m := by
  induction u generalizing s m with
  | nil =>
    rw [map_nil] at p
    cases p
    exact ⟨fun _ => ∅,by constructor <;> simp,by simp [rskSize]⟩
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := pairwise_cons.mp ho
    rw [map_cons] at p
    cases p with
    | skip _ p =>
      obtain ⟨S,h,he⟩ := ih hu p
      exact ⟨S,rskFamilySkip a h,he⟩
    | take i hx p =>
      obtain ⟨S,h,he⟩ := ih hu p
      have hn : a ∉ S i := fun e => lt_irrefl a (ha a (h.mem i a e))
      exact ⟨_,rskFamilyPush ha hx h,(rskAddSize hn).trans (congrArg (· + 1) he)⟩

end TrimmedKeyl487
