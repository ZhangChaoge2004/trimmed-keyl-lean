import Papers.TrimmedKeyl487.PauliBin

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

abbrev PairRecord := Fin 4 × Bool × Bool
abbrev PairBits := Fin 2 × Fin 2

def pauliPairEffect (z : PairRecord) : CMatrix PairBits :=
  (4:ℂ)⁻¹ • kronecker (pauliBin z.1 z.2.1) (pauliBin z.1 z.2.2)

theorem pairAxisSum (a : Fin 4) :
    ∑ x, ∑ y, kronecker (pauliBin a x) (pauliBin a y) = 1 := by
  have hs : ∑ x, pauliBin a x = 1 := (pauliBinPOVM a).sum_eq_one
  ext i j
  have h (p q : Fin 2) := congrArg (fun B : CMatrix (Fin 2) => B p q) hs
  simp only [Matrix.sum_apply] at h
  simp only [Matrix.sum_apply,Matrix.kronecker,Matrix.kroneckerMap_apply,← Finset.mul_sum,
    ← Finset.sum_mul,h]
  exact congrArg (fun B : CMatrix PairBits => B i j)
    (Matrix.one_kronecker_one (α:=ℂ) (m:=Fin 2) (n:=Fin 2))

def pauliPair : POVM PairRecord PairBits where
  effects := pauliPairEffect
  pos z := (((pauliBinPOVM z.1).pos z.2.1).kronecker ((pauliBinPOVM z.1).pos z.2.2)).smul
    (show 0 ≤ (4:ℂ)⁻¹ by positivity)
  sum_eq_one := by
    simp only [Fintype.sum_prod_type,pauliPairEffect,← Finset.smul_sum,pairAxisSum]
    norm_num [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]

end
end TrimmedKeyl487
