import Papers.TrimmedKeyl487.BellTensor

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

abbrev BellIndex (n : ℕ) := PairSide n × PairSide n
abbrev BellRecord (n : ℕ) := Fin n → PairRecord

def bellPauli (n : ℕ) : POVM (BellRecord n) (BellIndex n) where
  effects z := ((productLocal (fun _ : Fin n => pauliPair)).effects z).submatrix
    (pairOrder n).symm (pairOrder n).symm
  pos z := ((productLocal (fun _ : Fin n => pauliPair)).pos z).submatrix _
  sum_eq_one := by
    ext i j
    have h := congrArg (fun A : CMatrix (Fin n → PairBits) =>
      A ((pairOrder n).symm i) ((pairOrder n).symm j))
      (productLocal (fun _ : Fin n => pauliPair)).sum_eq_one
    simpa only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.one_apply,
      Equiv.apply_eq_iff_eq] using h

def bellValue (u : Fin n → Bool) (z : BellRecord n) := ∏ i, bellScore (u i) (z i)

theorem bellValueAbs (u : Fin n → Bool) (z : BellRecord n) : |bellValue u z| = 1 := by
  simp [bellValue,Finset.abs_prod,bellScoreAbs]

theorem bellPOVMRead (u : Fin n → Bool) :
    ∑ z, (bellValue u z : ℂ) • (bellPauli n).effects z = (bellFamily u).state.matrix := by
  ext i j
  have h := congrArg (fun A : CMatrix (Fin n → PairBits) =>
    A ((pairOrder n).symm i) ((pairOrder n).symm j)) (bellFactorRead u)
  simpa only [Matrix.sum_apply,Matrix.submatrix_apply,Matrix.smul_apply,
    Equiv.apply_symm_apply,bellPauli,bellValue] using h

end
end TrimmedKeyl487
