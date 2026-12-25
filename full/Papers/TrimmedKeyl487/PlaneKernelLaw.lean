import Papers.TrimmedKeyl487.PlaneKernel

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem planeKernelLaw (hn : 0 < n) (hj : Jᴴ * J = 1) :
    planeKernel n hj ∘ₘ rotations b = planeRecordLaw n b (J * Jᴴ) := by
  ext S hs
  rw [Measure.bind_apply hs (planeKernel n hj).measurable.aemeasurable]
  simp_rw [fun W => planeKernelValue n hj W hs]
  exact planeExperiment hn hj hs

theorem planeKernelFrame (hn : 0 < n) (hj : Jᴴ * J = 1)
    {L : Matrix (Fin d) (Fin b) ℂ} (hl : Lᴴ * L = 1) (he : J*Jᴴ = L*Lᴴ) :
    planeKernel n hj ∘ₘ rotations b = planeKernel n hl ∘ₘ rotations b := by
  rw [planeKernelLaw hn hj,planeKernelLaw hn hl,he]

end
end TrimmedKeyl487
