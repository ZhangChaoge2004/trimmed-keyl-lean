import Papers.TrimmedKeyl487.PlaneKernelLaw

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {J : Matrix (Fin d) (Fin b) ℂ}

theorem reflectionExperiment {s : ℕ} [NeZero s] [NeZero (2*s)] (hn : 0 < n)
    {J L : Matrix (Fin (2*s)) (Fin s) ℂ} (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hc : L * Lᴴ = 1-J*Jᴴ) (K : Kernel (Outcome (2*s) n) Bool) [IsMarkovKernel K] :
    ((K ∘ₘ (planeKernel n hj ∘ₘ rotations s)).real {true} +
      (K ∘ₘ (planeKernel n hl ∘ₘ rotations s)).real {false}) / 2 ≤
        1/2 + (n:ℝ)/(2*Real.sqrt ((2*s:ℕ):ℝ)) := by
  rw [planeKernelLaw hn hj,planeKernelLaw hn hl,hc]
  exact reflectionBarrier hn (Nat.pos_of_ne_zero (NeZero.ne s)) (isoPlane hj) K

end
end TrimmedKeyl487
