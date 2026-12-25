import Papers.TrimmedKeyl487.SwapTrace
import Papers.TrimmedKeyl487.Irreducible

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def contentOp (b d n : ℕ) : CMatrix (Word d n) :=
  ∑ σ : Equiv.Perm (Fin n), (placeAction b σ).trace • placeAction d σ⁻¹

theorem contentEmpty (b d : ℕ) : contentOp b d 0 = 1 := by
  rw [contentOp,Fintype.sum_unique]
  have he : (default : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  rw [he,inv_one,placeOne,placeOne,trace_one,QIT.tensorPower_card,pow_zero,Nat.cast_one,one_smul]

theorem frontSelfAdjoint (d : ℕ) (p : Fin (n+1)) : (frontSwap d p)ᴴ = frontSwap d p :=
  placeStar d (Equiv.swap 0 p)

theorem insertAdjoint (d : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    placeAction d (Equiv.Perm.decomposeFin.symm (p,σ))⁻¹ =
      ((1 : CMatrix (Fin d)) ⊗ₖ placeAction d σ⁻¹) * frontSwap d p := by
  rw [← placeStar,insertPlace]
  change (frontSwap d p * ((1 : CMatrix (Fin d)) ⊗ₖ placeAction d σ))ᴴ = _
  rw [conjTranspose_mul,frontSelfAdjoint,conjTranspose_kronecker,conjTranspose_one,placeStar]

theorem weightedFront (b d n : ℕ) :
    ∑ p : Fin (n+1), (if p = 0 then (b : ℂ) else 1) • frontSwap d p =
      (b : ℂ) • (1 : CMatrix (Fin d × Word d n)) + headExchange d n := by
  have hz : frontSwap d (0 : Fin (n+1)) = 1 := by
    rw [frontSwap,Equiv.swap_self]
    exact placeOne _ _
  rw [Fin.sum_univ_succ,ite_eq_left rfl,hz]
  congr 1
  simp only [Fin.succ_ne_zero,ite_false,one_smul]
  exact (headSwapSum d n).symm

theorem contentStepTerm (b d : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    (placeAction b (Equiv.Perm.decomposeFin.symm (p,σ))).trace •
      placeAction d (Equiv.Perm.decomposeFin.symm (p,σ))⁻¹ =
      ((1 : CMatrix (Fin d)) ⊗ₖ ((placeAction b σ).trace • placeAction d σ⁻¹)) *
        ((if p = 0 then (b : ℂ) else 1) • frontSwap d p) := by
  rw [insertedTrace,insertAdjoint]
  rw [kronecker_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
  rfl

theorem contentStep (b d n : ℕ) :
    contentOp b d (n+1) = ((1 : CMatrix (Fin d)) ⊗ₖ contentOp b d n) *
      ((b : ℂ) • (1 : CMatrix (Fin d × Word d n)) + headExchange d n) := by
  rw [contentOp,← Equiv.sum_comp (Equiv.Perm.decomposeFin (n := n)).symm,
    Fintype.sum_prod_type,← weightedFront,contentOp,kronSumRight,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.sum_mul]
  exact Finset.sum_congr rfl (fun σ _ => contentStepTerm b d p σ)

end
end TrimmedKeyl487
