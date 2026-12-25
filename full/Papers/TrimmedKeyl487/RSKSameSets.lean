import Papers.TrimmedKeyl487.RSKIndexStamp

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskSameSets : rskPositions (rskIndexStamp w) S ↔ rskPositions w S := by
  refine and_congr_right fun _ => ?_
  constructor
  · exact fun h i a ha b hb hab => (rskIndexLT hab).mp (h i a ha b hb hab)
  · exact fun h i a ha b hb hab => (rskIndexLT hab).mpr (h i a ha b hb hab)

theorem rskIndexShapes (w : Fin n → α) (j : ℕ) :
    rskHeight (rskTable (ofFn (rskIndexStamp w))) j =
    rskHeight (rskTable (ofFn w)) j := by
  rw [rskIndexWord]
  exact rskHeightOfShape (rskStandardShape _) j

end TrimmedKeyl487
