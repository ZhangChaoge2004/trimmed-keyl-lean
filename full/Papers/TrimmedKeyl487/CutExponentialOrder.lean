import Papers.TrimmedKeyl487.SplitDiscardOrder

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem cutConjugateOrder {ι κ : Type} [Fintype ι] [Fintype κ]
    (B : Matrix ι κ ℂ) {X Y : CMatrix ι} (h : X ≤ Y) : Bᴴ * X * B ≤ Bᴴ * Y * B := by
  apply Matrix.le_iff.mpr
  rw [← Matrix.sub_mul,← Matrix.mul_sub]
  exact (Matrix.le_iff.mp h).conjTranspose_mul_mul_same _

theorem cutExponentialOrder [NeZero d] (h : Fin k → Fin (d+1)) (K : ℕ)
    {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    cutEffect h K (exp (flowExponent (shortCols h K) A t)) ≤
      Real.exp (t * discarded h K) • exp (flowExponent h A t) := by
  have hc := cutConjugateOrder (cartan h K) (splitDiscardOrder h K ha hn ht hh)
  rwa [Matrix.mul_smul,Matrix.smul_mul,splitExpCompression h K ha t] at hc

end
end TrimmedKeyl487
