import Papers.TrimmedKeyl487.RSKRecover

open QIT QIT.TensorPower
namespace TrimmedKeyl487
open List
variable {d n : ℕ}
open scoped Classical

abbrev RSKFiber (a : Diagram d n) := {w : Fin n → Fin d // rskDiagram w = a}

def rskOutput (a : Diagram d n) (w : RSKFiber a) : List (List (Fin d)) := rskTable (ofFn w.val)

abbrev RSKImage (a : Diagram d n) := ↥(Set.range (rskOutput a))

def rskEncode (a : Diagram d n) (w : RSKFiber a) : StandardTableau a × RSKImage a :=
  (rskRecording w.val w.property,⟨rskOutput a w,w,rfl⟩)

theorem rskEncodeInjective (a : Diagram d n) : Function.Injective (rskEncode a) := by
  intro w v he
  refine Subtype.ext (rskRecover n w.val v.val ?_ ?_)
  · exact congrArg (fun y : StandardTableau a × RSKImage a => y.2.val) he
  · exact congrArg (fun y : StandardTableau a × RSKImage a => y.1.val) he

theorem rskFiberBound (a : Diagram d n) :
    Fintype.card (RSKFiber a) ≤ multiplicity a * Fintype.card (RSKImage a) := by
  have h := Fintype.card_le_of_injective (rskEncode a) (rskEncodeInjective a)
  rwa [Fintype.card_prod,rskRecordingCount] at h

end TrimmedKeyl487
