import Papers.TrimmedKeyl487.IndexQuery
import Mathlib.Data.Matrix.ColumnRowPartitioned

open Matrix QIT
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

def stackWord (x : SignWord m s) (p q : ℝ) : Matrix (Fin s ⊕ Fin m) (Fin s) ℂ :=
  fromRows (p • (1 : CMatrix (Fin s))) (q • complexMat (signMat x))

theorem stackTrace (hm : 0 < m) (x : SignWord m s) (p q : ℝ) :
    ((stackWord x p q)ᴴ * stackWord x p q).trace =
      (↑((p^2+q^2)*s:ℝ):ℂ) := by
  simp only [stackWord,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows,conjTranspose_smul,star_trivial,conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,trace_add,trace_smul,trace_one,
    Fintype.card_fin,complexGramTrace,signSelf hm,Complex.real_smul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast]
  ring

theorem stackRead (x y : SignWord m s) (p q : ℝ) :
    ((stackWord x p q)ᴴ * (codeBlock y * stackWord x p q)).trace =
      (↑(p*q/5 * ((signMat y)ᵀ * signMat x).trace):ℂ) := by
  simp only [stackWord,codeBlock,offBlock,conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_smul,star_trivial,conjTranspose_one,Matrix.smul_mul,Matrix.mul_smul,
    fromBlocks_mul_fromRows,fromCols_mul_fromRows,Matrix.zero_mul,smul_zero,zero_add,
    add_zero,Matrix.one_mul,Matrix.mul_one,trace_smul,trace_add,complexGramTrace,
    signCrossSymm x y,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  ring

end
end TrimmedKeyl487
