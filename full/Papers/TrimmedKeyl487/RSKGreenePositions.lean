import Papers.TrimmedKeyl487.RSKUnion

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskGreenePositions (k : ℕ) (w : Fin n → α) :
    IsGreatest {m | ∃ S : Fin k → Finset (Fin n),
      rskPositions w S ∧ (Finset.univ.biUnion S).card = m}
      (∑ j ∈ Finset.range k, rskHeight (rskTable (ofFn w)) j) := by
  have h := rskGreene k (ofFn w)
  exact ⟨rskPackPositions.mp h.1,fun _ he => h.2 (rskPackPositions.mpr he)⟩

theorem rskChainsAttain (k : ℕ) (w : Fin n → α) :
    ∃ S : Fin k → Finset (Fin n), rskPositions w S ∧
      rskSize S = ∑ j ∈ Finset.range k, rskHeight (rskTable (ofFn w)) j := by
  obtain ⟨S,hs,he⟩ := (rskGreenePositions k w).1
  exact ⟨S,hs,(rskUnionSize hs).symm.trans he⟩

end TrimmedKeyl487
