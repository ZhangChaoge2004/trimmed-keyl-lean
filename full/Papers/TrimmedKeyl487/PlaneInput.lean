import Papers.TrimmedKeyl487.ReflectionBarrier
import Papers.TrimmedKeyl487.BornMeasure

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

def planeInput (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b) :=
  ((planeKet hj W).tensorPower n).state.matrix

omit [NeZero d] in
theorem planeInputMeas (n : ℕ) (hj : Jᴴ * J = 1) : Measurable (planeInput n hj) := by
  unfold planeInput
  simp_rw [pureCopies,planeKetState]
  exact copiesMeas (planeDrawContinuous J).measurable n

omit [NeZero d] in
theorem planeInputPos (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b) :
    (planeInput n hj W).PosSemidef := ((planeKet hj W).tensorPower n).state.pos

omit [NeZero d] in
theorem planeInputTrace (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b) :
    (planeInput n hj W).trace = 1 := ((planeKet hj W).tensorPower n).state.trace_eq_one

end
end TrimmedKeyl487
