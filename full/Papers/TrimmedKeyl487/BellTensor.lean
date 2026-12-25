import Papers.TrimmedKeyl487.BellFamily
import Papers.TrimmedKeyl487.FactorRead

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

def pairOrder (n : ℕ) : (Fin n → PairBits) ≃ PairSide n × PairSide n :=
  Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 2) (fun _ => Fin 2)

theorem bellFactor (u : Fin n → Bool) :
    factorMatrix (fun i => (PureVector.maximallyEntangled (bellFlip (u i))).state.matrix) =
      (bellFamily u).state.matrix.submatrix (pairOrder n) (pairOrder n) := by
  ext x y
  rw [factorEntry,Matrix.submatrix_apply,bellFamily,pairedEntry]
  simp only [pairedEntry,Fintype.prod_ite_zero,Fintype.card_fin,Finset.prod_const,
    Finset.card_univ,inv_pow,PairSide,Fintype.card_fun,Nat.cast_pow,forall_and,funext_iff,
    bellMatching,Equiv.piCongrRight_apply,Pi.map_apply]
  rfl

theorem bellFactorRead (u : Fin n → Bool) :
    (∑ z, ((∏ i, bellScore (u i) (z i) : ℝ) : ℂ) •
      (productLocal (fun _ : Fin n => pauliPair)).effects z) =
      (bellFamily u).state.matrix.submatrix (pairOrder n) (pairOrder n) := by
  rw [productLocalRead (fun _ : Fin n => pauliPair) (fun i => bellScore (u i))]
  simp only [bellRead,bellFactor]

end
end TrimmedKeyl487
