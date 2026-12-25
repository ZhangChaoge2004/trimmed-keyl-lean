import Papers.TrimmedKeyl487.BellExpansion

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

def bellScore (b : Bool) (z : PairRecord) : ℝ :=
  bellSign b z.1 * (outcomeSign z.2.1 * outcomeSign z.2.2)

theorem bellScoreAbs (b : Bool) (z : PairRecord) : |bellScore b z| = 1 := by
  simp only [bellScore,abs_mul,bellAbs,outcomeAbs,one_mul]

theorem pairAxisRead (a : Fin 4) :
    ∑ x, ∑ y, ((outcomeSign x : ℂ) * outcomeSign y) •
      kronecker (pauliBin a x) (pauliBin a y) =
        kronecker (pauliLetter a) (pauliLetter a) := by
  ext i j
  have h (p q : Fin 2) := congrArg (fun B : CMatrix (Fin 2) => B p q) (pauliBinRead a)
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.kronecker,Matrix.kroneckerMap_apply]
  simp_rw [mul_mul_mul_comm (outcomeSign _ : ℂ) (outcomeSign _ : ℂ) (pauliBin _ _ _ _) _]
  simp only [← Finset.mul_sum,← Finset.sum_mul,h]

theorem bellRead (b : Bool) : ∑ z, (bellScore b z : ℂ) • pauliPair.effects z =
    (PureVector.maximallyEntangled (bellFlip b)).state.matrix := by
  rw [← bellExpansion]
  simp only [Fintype.sum_prod_type,pauliPair,pauliPairEffect,bellScore,Complex.ofReal_mul]
  have h (c : ℂ) (X : CMatrix PairBits) :
      c • ((4:ℂ)⁻¹ • X) = (4:ℂ)⁻¹ • (c • X) := smul_comm _ _ _
  simp only [h,← Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [mul_smul (bellSign b a : ℂ),← Finset.smul_sum,pairAxisRead]

end
end TrimmedKeyl487
