import Papers.TrimmedKeyl487.RSKComplement

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

theorem rskTraceRemainder {A : CMatrix (RepIndex a)} {D : CMatrix (RSKImage a)}
    (h : rskSelectRows a * A = D * rskSelectRows a) :
    ((rskComplement a)ᴴ * A * rskComplement a).trace = A.trace - D.trace := by
  rw [rskComplementSelf,trace_mul_cycle,rskComplementSquare,rskComplement,Matrix.sub_mul,
    Matrix.one_mul,trace_sub,Matrix.mul_assoc,h,trace_mul_comm,Matrix.mul_assoc,
    rskRightIdentity,Matrix.mul_one]

theorem rskTraceBound {A : CMatrix (RepIndex a)} {D : CMatrix (RSKImage a)}
    (hp : A.PosSemidef) (h : rskSelectRows a * A = D * rskSelectRows a) :
    D.trace.re ≤ A.trace.re := by
  have hh := (Complex.nonneg_iff.mp
    (hp.conjTranspose_mul_mul_same (rskComplement a)).trace_nonneg).1
  rwa [rskTraceRemainder h,Complex.sub_re,sub_nonneg] at hh

end TrimmedKeyl487
