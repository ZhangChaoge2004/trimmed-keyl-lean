import Papers.TrimmedKeyl487.RSKWidthStep

namespace TrimmedKeyl487
open List
variable {d n : ℕ} (w : Fin (n+1) → Fin d)

def rskPrior (i : Fin n) := w i.castSucc

theorem rskLastInsert :
    rskTable (ofFn w) = rskInsert (w (Fin.last n)) (rskTable (ofFn (rskPrior w))) := by
  rw [ofFn_succ_last,rskSnoc]
  rfl

theorem rskDepthBound :
    rskDepth (w (Fin.last n)) (rskTable (ofFn (rskPrior w))) < d := by
  let t := rskTable (ofFn (rskPrior w))
  let x := w (Fin.last n)
  have hp : 0 < rskWidth (rskTable (ofFn w)) (rskDepth x t) := by
    rw [rskLastInsert]
    change 0 < rskWidth (rskInsert x t) (rskDepth x t)
    rw [rskWidthStep,ite_eq_left rfl]
    omega
  exact ((rskTranspose (rskTableColumns (ofFn w)) _ _).mpr hp).trans_le (rskHeightBound w 0)

def rskNewRow : Fin d := ⟨_,rskDepthBound w⟩

end TrimmedKeyl487
