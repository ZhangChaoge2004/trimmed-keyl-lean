import Papers.TrimmedKeyl487.RSKRightInverse

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskComplement (a : Diagram d n) : CMatrix (RepIndex a) :=
  1 - rskRightInverse a * rskSelectRows a

theorem rskComplementSelf (a : Diagram d n) : (rskComplement a)ᴴ = rskComplement a := by
  rw [rskComplement,conjTranspose_sub,conjTranspose_one,rskRowSelfAdjoint]

theorem rskSelectComplement (a : Diagram d n) : rskSelectRows a * rskComplement a = 0 := by
  rw [rskComplement,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,rskRightIdentity,
    Matrix.one_mul,sub_self]

theorem rskComplementSquare (a : Diagram d n) : rskComplement a * rskComplement a = rskComplement a := by
  calc
    _ = (1 - rskRightInverse a * rskSelectRows a) * rskComplement a := rfl
    _ = _ := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,rskSelectComplement,Matrix.mul_zero,
        sub_zero]

end TrimmedKeyl487
