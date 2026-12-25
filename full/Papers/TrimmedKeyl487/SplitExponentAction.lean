import Papers.TrimmedKeyl487.DiscardGeneratorFloor

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] (h : Fin k → Fin (d+1)) (K : ℕ)

theorem splitSumLinear {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (A C : CMatrix ι) (B D : CMatrix κ) (s u : ℝ) :
    splitSum (s • A + u • C) (s • B + u • D) = s • splitSum A B + u • splitSum C D := by
  simp only [splitSum,add_kronecker,kronecker_add,smul_kronecker,kronecker_smul,smul_add]
  abel

theorem splitExponentAction {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    splitSum (flowExponent (shortCols h K) A t) (flowExponent (longCols h K) A t) *
      cartan h K = cartan h K * flowExponent h A t := by
  have hb : (A*A).IsHermitian := by rw [IsHermitian,conjTranspose_mul,ha.eq]
  simp only [flowExponent,splitSumLinear,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,
    Matrix.mul_smul,cartanGenerator h K ha,cartanGenerator h K hb]

theorem splitExpCompression {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (cartan h K)ᴴ *
      exp (splitSum (flowExponent (shortCols h K) A t) (flowExponent (longCols h K) A t)) *
      cartan h K = exp (flowExponent h A t) :=
  expCompression _ _ _ (cartanIso h K) (splitExponentAction h K ha t)

end
end TrimmedKeyl487
