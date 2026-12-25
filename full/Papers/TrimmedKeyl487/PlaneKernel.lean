import Papers.TrimmedKeyl487.PlaneInput

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

def planeKernel (n : ℕ) (hj : Jᴴ * J = 1) : Kernel (Rotation b) (Outcome d n) :=
  bornKernel (trimmedPOVM d n) (planeInputMeas n hj) (planeInputPos n hj)

theorem planeKernelMarkov (n : ℕ) (hj : Jᴴ * J = 1) : IsMarkovKernel (planeKernel n hj) :=
  bornMarkov _ _ _ (planeInputTrace n hj)

theorem planeKernelValue (n : ℕ) (hj : Jᴴ * J = 1) (W : Rotation b)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    planeKernel n hj W S = ENNReal.ofReal (((trimmedPOVM d n).effect S *
      ((planeKet hj W).tensorPower n).state.matrix).trace.re) :=
  bornKernelValue _ (planeInputMeas n hj) (planeInputPos n hj) W hs

end
end TrimmedKeyl487
