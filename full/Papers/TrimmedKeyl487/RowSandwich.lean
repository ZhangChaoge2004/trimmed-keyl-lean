import Papers.TrimmedKeyl487.FirstFlag
import Papers.TrimmedKeyl487.DensityLaw
import Papers.TrimmedKeyl487.Success

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} {P : CMatrix (Fin d)}

theorem rankOneSandwich (P : CMatrix (Fin d)) {Q : CMatrix (Fin d)} (hq : isPlane 1 Q) :
    Q * P * Q = (P * Q).trace • Q := by
  obtain ⟨J,hj,rfl⟩ := planeHasFrame hq
  have he : Jᴴ * P * J = (P * (J * Jᴴ)).trace • (1 : CMatrix (Fin 1)) := by
    rw [← Matrix.mul_assoc,trace_mul_comm _ Jᴴ,← Matrix.mul_assoc]
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.trace]
  rw [Matrix.mul_assoc J Jᴴ,← Matrix.mul_assoc _ J Jᴴ,Matrix.mul_assoc J (Jᴴ * P) J,
    he,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul]

variable [NeZero d]

theorem rowSandwich (n : ℕ) (hp : P.IsHermitian) {Q : CMatrix (Fin d)} (hq : isPlane 1 Q) :
    planeScore (rowLabel d n) (repAction (rowLabel d n) P) Q = (P * Q).trace.re ^ n := by
  let a := rowLabel d n
  let R := repAction a Q
  have hr : R * R = R := by unfold R repAction; rw [← modelMul,hq.2.1]
  have ht : R.trace = 1 := by
    rw [show R = repAction a Q from rfl,isPlaneSectorTrace _ hq,(rowMultiplicity d n).2,Nat.cast_one]
  have he : R * repAction a P * R = (P*Q).trace ^ n • R := by
    change repAction a Q * repAction a P * repAction a Q = _ • repAction a Q
    rw [← repHomogeneous,← rankOneSandwich P hq,repAction,modelMul,modelMul]
  have hc : (repAction a P * R).trace = ((P * Q).trace.re : ℂ)^n := by
    have hx := congrArg Matrix.trace he
    rw [Matrix.mul_assoc,trace_mul_comm R,Matrix.mul_assoc,hr,trace_smul,ht,
      smul_eq_mul,mul_one] at hx
    rw [traceRealPair hp hq.1,hx]
  change (repAction a P * R).trace.re = _
  rw [hc,← Complex.ofReal_pow,Complex.ofReal_re]

end
end TrimmedKeyl487
