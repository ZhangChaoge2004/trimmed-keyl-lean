import Papers.TrimmedKeyl487.CutExponentialOrder

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] (h : Fin k → Fin (d+1))

theorem modelGenBasisExp {A : CMatrix (Fin d)} (ha : A.IsHermitian) (t : ℝ) :
    (modelBasis h)ᴴ * exp (t • TKBounds.sectorGenerator h A) * modelBasis h =
      exp (t • modelGen h A) := by
  apply expCompression _ _ (modelBasis h) (basisIso _)
  rw [Matrix.smul_mul,Matrix.mul_smul,genOnBasis h ha]

theorem fullSquareExponential {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    exp (flowExponent h A t) ≤
      Real.exp (TKBounds.sectorEta t * (∑ i, (h i).val : ℕ)) • exp (t • modelGen h A) := by
  have hp := TKBounds.cartanExpPositive _ (show star _ = _ from (modelGenStar h ha).eq) t
  refine quadraticDeterminesOrder (retainedExpPositive h ha t).isHermitian ?_ ?_
  · rw [IsHermitian,conjTranspose_smul,star_trivial,hp.isHermitian.eq]
  intro x
  change TKBounds.sectorQuadratic x _ ≤ TKBounds.sectorQuadratic x _
  rw [TKBounds.sectorQuadraticScale,← flowBasisExp h ha,← modelGenBasisExp h ha,
    modelQuadratic,modelQuadratic,Nat.cast_sum]
  exact TKBounds.cartanSquareExponential h A ha hn t _ (TKBounds.sectorEtaSmall ht hh).1 _

theorem fullSquareOrder {A : CMatrix (Fin d)} (ha : A.IsHermitian) (hn : ‖A‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (hh : t ≤ 1/2) :
    exp (flowExponent h A t) ≤ Real.exp ((∑ i, (h i).val : ℕ) * t^2) • exp (t • modelGen h A) := by
  refine (fullSquareExponential h ha hn ht hh).trans (smul_le_smul_of_nonneg_right ?_ ?_)
  · apply Real.exp_le_exp.mpr
    rw [mul_comm]
    have hb := logCostSeriesQuadratic ht hh
    exact mul_le_mul_of_nonneg_left (hb.1.trans hb.2) (Nat.cast_nonneg _)
  · exact (TKBounds.cartanExpPositive _ (show star _ = _ from (modelGenStar h ha).eq) t).nonneg

end
end TrimmedKeyl487
