import Papers.TrimmedKeyl487.BalancedReflection

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder MatrixOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b : ℕ} {P : CMatrix (Fin d)}

theorem planeEffect (hp : isPlane b P) : P ≤ 1 :=
  Matrix.le_iff.mpr (planePSD (projectionComplement hp))

def knownReflection (hp : isPlane b P) : POVM Bool (Fin d) :=
  POVM.binaryOfEffect P (planePSD hp) (planeEffect hp)

theorem knownReflectionEffects (hp : isPlane b P) :
    (knownReflection hp).effects true = (1/2 : ℂ) • (1 + reflectionMatrix P) ∧
    (knownReflection hp).effects false = 1 - (1/2 : ℂ) • (1 + reflectionMatrix P) := by
  rw [reflectionRecover]
  exact ⟨rfl,rfl⟩

theorem knownReflectionAtom (hp : isPlane b P) (ρ : State (Fin d)) (z : Bool)
    (h : (knownReflection hp).effects z * ρ.matrix = ρ.matrix) :
    localLaw (knownReflection hp) ρ {z} = 1 := by
  rw [localAtom,trace_mul_comm,h,ρ.trace_eq_one,Complex.one_re,ENNReal.ofReal_one]

end
end TrimmedKeyl487
