import Papers.TrimmedKeyl487.KnownReflection
import Papers.TrimmedKeyl487.ReflectionExperiment

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b : ℕ} {P : CMatrix (Fin d)}

theorem reflectionExact (hp : isPlane b P) (ρ σ : State (Fin d))
    (hρ : P * ρ.matrix = ρ.matrix) (hσ : (1-P) * σ.matrix = σ.matrix) :
    localLaw (knownReflection hp) ρ {true} = 1 ∧ localLaw (knownReflection hp) σ {false} = 1 :=
  ⟨knownReflectionAtom hp ρ true hρ,knownReflectionAtom hp σ false hσ⟩

theorem reflectionExactHaar [NeZero b] (hp : isPlane b P)
    {J L : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) (hl : Lᴴ * L = 1)
    (hpj : P = J * Jᴴ) (hpl : 1-P = L * Lᴴ) (U V : Rotation b) :
    localLaw (knownReflection hp) (planeKet hj U).state {true} = 1 ∧
    localLaw (knownReflection hp) (planeKet hl V).state {false} = 1 := by
  apply reflectionExact
  · rw [planeKetState,hpj,planeDrawInside hj]
  · rw [planeKetState,hpl,planeDrawInside hl]

end
end TrimmedKeyl487
