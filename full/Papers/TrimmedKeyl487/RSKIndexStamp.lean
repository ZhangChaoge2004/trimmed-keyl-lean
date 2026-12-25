import Papers.TrimmedKeyl487.RSKGreenePositions

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

def rskIndexStamp (w : Fin n → α) (a : Fin n) : α ×ₗ ℕ := toLex (w a,1+a.val)

omit [LinearOrder α] in
theorem rskIndexWord (w : Fin n → α) :
    ofFn (rskIndexStamp w) = rskStandardize (ofFn w) := by
  apply List.ext_getElem
  · simp [rskStandardize]
  · intro i hi hj
    simp [rskStandardize,rskIndexStamp,getElem_zipIdx]

theorem rskIndexLT {a b : Fin n} (hab : a < b) :
    rskIndexStamp w b < rskIndexStamp w a ↔ w b < w a := by
  have ht : rskEarlier (rskIndexStamp w a) (rskIndexStamp w b) :=
    fun _ => Nat.add_lt_add_left hab 1
  exact rskLaterLT ht

end TrimmedKeyl487
