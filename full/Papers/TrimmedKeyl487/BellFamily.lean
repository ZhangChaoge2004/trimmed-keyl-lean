import Papers.TrimmedKeyl487.BellRead

open QIT Matrix
open scoped ComplexOrder MatrixOrder
namespace TrimmedKeyl487
noncomputable section
variable {n M N : ℕ}

abbrev PairSide (n : ℕ) := Fin n → Fin 2

def bellMatching (u : Fin n → Bool) : PairSide n ≃ PairSide n :=
  Equiv.piCongrRight (fun i => bellFlip (u i))

def bellFamily (u : Fin n → Bool) := PureVector.maximallyEntangled (bellMatching u)

theorem bellMarginal (u : Fin n → Bool) :
    (bellFamily u).state.marginalA = State.maximallyMixed (PairSide n) :=
  PureVector.maximallyEntangled_marginalA _

theorem bellMarginalRank (u : Fin n → Bool) :
    (bellFamily u).state.marginalA.matrix.rank = 2^n := by
  rw [bellMarginal,Matrix.rank_of_isUnit _ State.maximallyMixed_posDef.isUnit]
  simp [PairSide]

theorem bellEntangled (hn : 0 < n) (u : Fin n → Bool)
    (v w : PureVector (PairSide n)) :
    (bellFamily u).state ≠ (v.prod w).state := by
  intro he
  have ht := bellMarginalRank u
  rw [he,PureVector.prod_state,State.marginalA_matrix,State.partialTraceB_prod] at ht
  exact (show 1 < (2:ℕ)^n by exact one_lt_pow₀ (by decide) hn.ne').not_ge
    (ht ▸ v.state_matrix_rank_le_one)

end
end TrimmedKeyl487
