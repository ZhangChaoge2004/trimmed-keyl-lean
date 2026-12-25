import Papers.TrimmedKeyl487.RSKSameSets

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskJointMaximum (k : ℕ) (w : Fin n → α) :
    IsGreatest {m | ∃ S : Fin k → Finset (Fin n), rskPositions w S ∧
      rskPositions (rskIndexStamp w) S ∧ (Finset.univ.biUnion S).card = m}
      (∑ j ∈ Finset.range k, rskHeight (rskTable (ofFn w)) j) := by
  have he := rskGreenePositions k (rskIndexStamp w)
  simp only [rskIndexShapes,rskSameSets] at he
  simpa only [rskSameSets,and_self_left] using he

end TrimmedKeyl487
