import Papers.TrimmedKeyl487.ReflectionScale
import Papers.TrimmedKeyl487.FixedList

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} {P : CMatrix (Fin (2*s))}

theorem reflectionList [NeZero (2*s)] (hp : isPlane s P) (F : ℝ) :
    validList F (fun _ : Fin 1 => reflectionMatrix P) ↔ ((2*s:ℕ):ℝ) ≤ F := by
  constructor
  · intro hv
    exact (reflectionBudget hp).symm.trans_le (hv 0).2.2
  · intro h _
    exact ⟨(reflectionProps hp).1,(reflectionNorm hp).le,(reflectionBudget hp).trans_le h⟩

end
end TrimmedKeyl487
