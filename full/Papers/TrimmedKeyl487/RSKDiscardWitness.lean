import Papers.TrimmedKeyl487.RSKDiscarded

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskDiscardWitness (K : ℕ) :
    ∃ S : Fin (rskLongCount w K) → Finset (Fin n), rskPositions w S ∧
      rskPositions (rskIndexStamp w) S ∧ rskSize S = loss (rskDiagram w) K ∧
      (Finset.univ.biUnion S).card = loss (rskDiagram w) K := by
  obtain ⟨S,hs,ht,he⟩ := (rskJointMaximum (rskLongCount w K) w).1
  rw [← rskDiscarded] at he
  exact ⟨S,hs,ht,(rskUnionSize hs).symm.trans he,he⟩

theorem rskLossBound (K : ℕ) : loss (rskDiagram w) K ≤ n := by
  obtain ⟨S,_,_,_,he⟩ := rskDiscardWitness w K
  rw [← he]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

theorem rskNoLoss (K : ℕ) (hk : d ≤ K) : loss (rskDiagram w) K = 0 := by
  rw [rskDiscarded,rskLongCount,rowAtPadding _ K hk]
  simp

end TrimmedKeyl487
