import Papers.TrimmedKeyl487.PlaneRecord

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {P : CMatrix (Fin d)} {J : Matrix (Fin d) (Fin b) ℂ}

theorem planeExperiment (hn : 0 < n) (hj : Jᴴ * J = 1)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    (∫⁻ W, ENNReal.ofReal (((trimmedPOVM d n).effect S *
      ((planeKet hj W).tensorPower n).state.matrix).trace.re) ∂rotations b) =
        planeRecordLaw n b (J * Jᴴ) S := by
  simp_rw [drawnEvent hn hj hs]
  rw [drawIntegral n hj,planeRecordEvent _ _ hs]

theorem planeAverageLaw (hn : 0 < n) (hj : Jᴴ * J = 1)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    (∫⁻ W, recordLaw (planeKet hj W).state.pos n S ∂rotations b) =
      planeRecordLaw n b (J * Jᴴ) S := by
  rw [← planeExperiment hn hj hs]
  simp_rw [fun W => protocolBorn (planeKet hj W).state.pos hs,pureCopies]

end
end TrimmedKeyl487
