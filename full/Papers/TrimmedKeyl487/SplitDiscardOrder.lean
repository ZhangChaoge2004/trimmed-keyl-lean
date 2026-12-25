import Papers.TrimmedKeyl487.SplitFlowBasis

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] (h : Fin k → Fin (d+1)) (K : ℕ)

theorem splitDiscardOrder {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    exp (flowExponent (shortCols h K) A t) ⊗ₖ (1 : CMatrix (ModelIndex (longCols h K))) ≤
      Real.exp (t * discarded h K) •
        exp (splitSum (flowExponent (shortCols h K) A t) (flowExponent (longCols h K) A t)) := by
  have hm : (splitSum (flowExponent (shortCols h K) A t)
      (flowExponent (longCols h K) A t)).IsHermitian := by
    simp only [IsHermitian,splitSum,conjTranspose_add,conjTranspose_kronecker,
      conjTranspose_one,(flowExponentStar _ ha t).eq]
  have hp := TKBounds.cartanExpPositive _ (show star _ = _ from hm.eq) 1
  rw [one_smul] at hp
  have hs := (retainedExpPositive (shortCols h K) ha t).kronecker
    (Matrix.PosSemidef.one (n := ModelIndex (longCols h K)))
  refine quadraticDeterminesOrder hs.isHermitian ?_ ?_
  · rw [IsHermitian,conjTranspose_smul,star_trivial,hp.isHermitian.eq]
  · intro x
    change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
    rw [TKBounds.sectorQuadraticScale,← splitFlowLeft h K ha,← splitFlowBasis h K ha,
      rectangularQuadratic,rectangularQuadratic,discarded,Nat.cast_sum]
    exact TKBounds.cartanDiscardExponential (shortCols h K) (longCols h K)
      A ha hn ht (TKBounds.sectorEtaSmall ht hh).1 _

end
end TrimmedKeyl487
