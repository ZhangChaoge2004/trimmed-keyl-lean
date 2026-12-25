import Papers.TrimmedKeyl487.RSKHeightBound

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin n → Fin d)

theorem rskMassAll {β : Type} (t : List (List β)) (h : (rskWord t).length ≤ n) :
    rskMass n t = (rskWord t).length := by
  induction t with
  | nil => rfl
  | cons r t ih =>
    rw [rskWord,length_append] at h ⊢
    change min n r.length + rskMass n t = _
    rw [min_eq_right (by omega),ih (by omega),Nat.add_comm]

theorem rskBoxCount : (∑ j ∈ Finset.range n, rskHeight (rskTable (ofFn w)) j) = n := by
  have he := (rskTablePerm (ofFn w)).length_eq.symm.trans length_ofFn
  rw [rskColumnsSum,rskMassAll _ he.le,he]

end TrimmedKeyl487
