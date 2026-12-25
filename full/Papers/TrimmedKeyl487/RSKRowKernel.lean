import Papers.TrimmedKeyl487.RSKSelectRows

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskRowKernel (x : RSKImage a → ℂ) (hx : x ᵥ* rskSelectRows a = 0) : x = 0 := by
  apply funext
  apply Fintype.linearIndependent_iff.mp (rskFlagIndependent a) x
  funext X
  rw [Finset.sum_apply]
  change x ⬝ᵥ (fun t => flagAmplitude (heights a) X (rskFlagIndex t)) = 0
  rw [← rskSelectApply,dotProduct_mulVec,hx,zero_dotProduct]

theorem rskFullRowRank (a : Diagram d n) : Function.Injective (rskSelectRows a).vecMul := by
  intro x y he
  apply sub_eq_zero.mp
  apply rskRowKernel
  rw [Matrix.sub_vecMul]
  exact sub_eq_zero.mpr he

end TrimmedKeyl487
