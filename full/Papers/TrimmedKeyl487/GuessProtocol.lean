import Papers.TrimmedKeyl487.GuessLaw
import Papers.TrimmedKeyl487.ContractionRead

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n r m : ℕ} {F : ℝ} {Y : Type} [MeasurableSpace Y]

theorem guessProtocol (M : GeneralPOVM Y (Word d n)) (hm : 1 ≤ m) :
    fixedSuccess M r 1 F (1/m) (1-1/m) := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  intro A hA
  refine ⟨Kernel.const Y (guessLaw m),inferInstance,?_⟩
  intro ρ hp ht _
  let := stateBornProb M hp ht
  rw [Measure.const_comp,measure_univ,one_smul,sub_sub_cancel]
  exact guessLawSuccess (contractionRead hp ht (hA 0).1 (hA 0).2.1)

end
end TrimmedKeyl487
