import Papers.TrimmedKeyl487.ReflectionProposition
import Papers.TrimmedKeyl487.Centered

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} {P : CMatrix (Fin (2*s))}

theorem reflectionTraceless (hp : isPlane s P) : (reflectionMatrix P).trace = 0 := by
  obtain ⟨J,hj,hp'⟩ := planeHasFrame hp
  have ht : P.trace = (s:ℂ) := by
    rw [hp',trace_mul_comm,hj,trace_one,Fintype.card_fin]
  rw [reflectionMatrix,trace_sub,trace_sub,trace_one,Fintype.card_fin,ht]
  push_cast
  ring

theorem reflectionBudget (hp : isPlane s P) :
    ((centered (reflectionMatrix P))ᴴ * centered (reflectionMatrix P)).trace.re =
      ((2*s:ℕ):ℝ) := by
  rw [centered,reflectionTraceless hp,zero_div,zero_smul,sub_zero,(reflectionProps hp).1.eq,
    (reflectionProps hp).2,trace_one,Fintype.card_fin,Complex.natCast_re]

theorem reflectionNorm [NeZero (2*s)] (hp : isPlane s P) : ‖reflectionMatrix P‖ = 1 := by
  let A : FlagUnitary (2*s) := ⟨reflectionMatrix P,by
    rw [Unitary.mem_iff,Matrix.star_eq_conjTranspose,(reflectionProps hp).1.eq]
    exact ⟨(reflectionProps hp).2,(reflectionProps hp).2⟩⟩
  exact CStarRing.norm_coe_unitary A

end
end TrimmedKeyl487
