import Papers.TrimmedKeyl487.RSKFullRowRank

open QIT Matrix
open scoped Classical ComplexOrder
namespace TrimmedKeyl487
variable {d n : ℕ} {a : Diagram d n}

noncomputable def rskRightInverse (a : Diagram d n) : Matrix (RepIndex a) (RSKImage a) ℂ :=
  (rskSelectRows a)ᴴ * (rskSelectRows a * (rskSelectRows a)ᴴ)⁻¹

theorem rskRightIdentity (a : Diagram d n) : rskSelectRows a * rskRightInverse a = 1 := by
  rw [rskRightInverse,← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (rskRowUnit a))

theorem rskRowSelfAdjoint (a : Diagram d n) :
    (rskRightInverse a * rskSelectRows a)ᴴ = rskRightInverse a * rskSelectRows a := by
  rw [rskRightInverse,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    (rskRowGram a).isHermitian.inv.eq,Matrix.mul_assoc]

end TrimmedKeyl487
