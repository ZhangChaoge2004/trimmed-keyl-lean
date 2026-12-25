import Papers.TrimmedKeyl487.ReflectionExact

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b : ℕ} {P : CMatrix (Fin d)}

theorem reflectionProposition {s n : ℕ} [NeZero s] [NeZero (2*s)] (hn : 0 < n)
    {P : CMatrix (Fin (2*s))} (hp : isPlane s P) :
    ∃ (J L : Matrix (Fin (2*s)) (Fin s) ℂ) (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1),
      P = J * Jᴴ ∧ 1-P = L * Lᴴ ∧
      (∀ (K : Kernel (Outcome (2*s) n) Bool) [IsMarkovKernel K],
        ((K ∘ₘ (planeKernel n hj ∘ₘ rotations s)).real {true} +
         (K ∘ₘ (planeKernel n hl ∘ₘ rotations s)).real {false}) / 2 ≤
           1/2 + (n:ℝ)/(2*Real.sqrt ((2*s:ℕ):ℝ))) ∧
      (∀ U V : Rotation s,
        localLaw (knownReflection hp) (planeKet hj U).state {true} = 1 ∧
        localLaw (knownReflection hp) (planeKet hl V).state {false} = 1) := by
  obtain ⟨J,hj,hpj⟩ := planeHasFrame hp
  obtain ⟨L,hl,hpl⟩ := planeHasFrame (balancedComplement hp rfl)
  refine ⟨J,L,hj,hl,hpj,hpl,?_,reflectionExactHaar hp hj hl hpj hpl⟩
  intro K _
  exact reflectionExperiment hn hj hl (by rw [← hpj,hpl]) K

end
end TrimmedKeyl487
