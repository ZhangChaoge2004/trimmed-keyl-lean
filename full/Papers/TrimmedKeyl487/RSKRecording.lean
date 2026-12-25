import Papers.TrimmedKeyl487.RSKRecord

open QIT QIT.TensorPower
namespace TrimmedKeyl487
open List
variable {d n : ℕ}

def rskRecording {a : Diagram d n} (w : Fin n → Fin d) (h : rskDiagram w = a) :
    StandardTableau a := ⟨rskRecord n w,(rskRecordWeight n w).trans (congrArg rows h),
      rskRecordPath n w⟩

theorem rskRecordingVal {a : Diagram d n} (w : Fin n → Fin d) (h : rskDiagram w = a) :
    (rskRecording w h).val = rskRecord n w := rfl

theorem rskRecordingCount (a : Diagram d n) :
    Fintype.card (StandardTableau a) = multiplicity a := (multiplicityCount a).symm

end TrimmedKeyl487
