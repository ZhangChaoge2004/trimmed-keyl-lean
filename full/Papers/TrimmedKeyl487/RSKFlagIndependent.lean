import Papers.TrimmedKeyl487.RSKPolynomialIndependent

open QIT MvPolynomial
namespace TrimmedKeyl487
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskFlagIndependent (a : Diagram d n) :
    LinearIndependent ℂ (fun t : RSKImage a => fun Y : CMatrix (Fin d) =>
      flagAmplitude (heights a) Y (rskFlagIndex t)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf
  apply Fintype.linearIndependent_iff.mp (rskPolynomialIndependent a) f
  apply MvPolynomial.funext
  intro x
  have he := congrFun hf (Matrix.of (fun i j => x (i,j)))
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  rw [map_sum,map_zero]
  simpa only [MvPolynomial.smul_eq_C_mul,map_mul,eval_C,rskPolynomialEval] using he

end TrimmedKeyl487
