import Papers.TrimmedKeyl487.RSKFlagIndex

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskStrictFromSteps {m : ℕ} (f : Fin m → Fin d)
    (h : ∀ i j, i.val + 1 = j.val → f i < f j) : StrictMono f := by
  cases m with
  | zero => exact fun ⦃i⦄ => Fin.elim0 i
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr (fun i => h i.castSucc i.succ rfl)

theorem rskFlagStrict (t : RSKImage a) (b : Fin n) : StrictMono (rskFlagIndex t b) :=
  rskStrictFromSteps _ (rskFlagAdjacent t b)

end TrimmedKeyl487
