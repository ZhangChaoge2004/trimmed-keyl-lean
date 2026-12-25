import Papers.TrimmedKeyl487.RSKFlagStrict
import Mathlib.Data.Finsupp.Basic

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

abbrev RSKPerms (a : Diagram d n) := ∀ b, Equiv.Perm (Fin (heights a b).val)
abbrev RSKExponent (d : ℕ) := (Fin d × Fin d) →₀ ℕ

def rskLetterPair (t : RSKImage a) (σ : RSKPerms a) (b : Fin n)
    (j : Fin (heights a b).val) : Fin d × Fin d :=
  (rskFlagIndex t b (σ b j), Fin.castLE (Nat.le_of_lt_succ (heights a b).isLt) j)

noncomputable def rskExponent (t : RSKImage a) (σ : RSKPerms a) : RSKExponent d :=
  ∑ b, ∑ j, Finsupp.single (rskLetterPair t σ b j) 1

theorem rskDiagonalRows (t : RSKImage a) :
    rskExponent t 1 = ∑ i, ∑ b, Finsupp.single (rskEntry t i b,i) 1 :=
  rskCellSum a (fun i b => Finsupp.single (rskEntry t i b,i) 1)

end TrimmedKeyl487
