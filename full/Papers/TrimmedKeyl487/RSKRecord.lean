import Papers.TrimmedKeyl487.RSKRowsStep
import Papers.TrimmedKeyl487.Polytabloid

open QIT QIT.TensorPower
namespace TrimmedKeyl487
open List
variable {d n : ℕ}

def rskRecord : (n : ℕ) → (Fin n → Fin d) → Word d n
  | 0, _ => PUnit.unit
  | n+1, w => (rskNewRow w,rskRecord n (rskPrior w))

theorem rskRecordWeight : ∀ (n : ℕ) (w : Fin n → Fin d),
    weight n (rskRecord n w) = rows (rskDiagram w)
  | 0, w => by
    funext i
    rw [rskDiagramWidth,ofFn_zero]
    rfl
  | n+1, w => by
    funext i
    rw [rskRowsStep]
    exact congrArg (fun z => (if i = rskNewRow w then 1 else 0) + z)
      (congrFun (rskRecordWeight n (rskPrior w)) i)

theorem rskRecordPath : ∀ (n : ℕ) (w : Fin n → Fin d), StandardPath n (rskRecord n w)
  | 0, _ => trivial
  | n+1, w => by
    rw [StandardPath,rskRecordWeight]
    exact ⟨rowsAntitone _,rskRecordPath n (rskPrior w)⟩

end TrimmedKeyl487
