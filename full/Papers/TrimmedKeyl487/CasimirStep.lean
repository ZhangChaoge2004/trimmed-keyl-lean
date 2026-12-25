import Papers.TrimmedKeyl487.Casimir

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def headExchange (d n : ℕ) : CMatrix (Fin d × Word d n) :=
  fun x y => genUnit n y.1 x.1 x.2 y.2

theorem headExchangeSum (d n : ℕ) :
    headExchange d n = ∑ i : Fin d, ∑ j : Fin d, single i j (1 : ℂ) ⊗ₖ genUnit n j i := by
  change (fun x y : Fin d × Word d n => genUnit n y.1 x.1 x.2 y.2) =
    (∑ i : Fin d, ∑ j : Fin d, single i j (1 : ℂ) ⊗ₖ genUnit n j i : CMatrix (Fin d × Word d n))
  ext ⟨i,u⟩ ⟨j,v⟩
  simp only [Matrix.sum_apply,kroneckerMap_apply,single_apply,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro p _ hp
    simp [hp]
  · simp

theorem casimirStepTerm (n : ℕ) (i j : Fin d) :
    genUnit (n+1) i j * genUnit (n+1) j i =
      single i i (1 : ℂ) ⊗ₖ (1 : CMatrix (Word d n)) +
      single i j (1 : ℂ) ⊗ₖ genUnit n j i +
      (single j i (1 : ℂ) ⊗ₖ genUnit n i j +
        (1 : CMatrix (Fin d)) ⊗ₖ (genUnit n i j * genUnit n j i)) := by
  let I : CMatrix (Fin d) := 1
  let J : CMatrix (Word d n) := 1
  change (single i j (1 : ℂ) ⊗ₖ J + I ⊗ₖ genUnit n i j) *
    (single j i (1 : ℂ) ⊗ₖ J + I ⊗ₖ genUnit n j i) = _
  dsimp only [I,J]
  simp only [Matrix.add_mul,Matrix.mul_add,← mul_kronecker_mul,Matrix.mul_one,
    Matrix.single_mul_single_same,one_mul]
  abel

theorem kronSumLeft {ι κ α : Type} [Fintype α] (f : α → CMatrix ι) (B : CMatrix κ) :
    (∑ i, f i) ⊗ₖ B = ∑ i, f i ⊗ₖ B := by
  ext p q
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.sum_mul]

theorem kronSumRight {ι κ α : Type} [Fintype α] (A : CMatrix ι) (f : α → CMatrix κ) :
    A ⊗ₖ (∑ i, f i) = ∑ i, A ⊗ₖ f i := by
  ext p q
  simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]

theorem casimirStep (d n : ℕ) :
    casimirOp d (n+1) =
      (d : ℂ) • (1 : CMatrix (Fin d × Word d n)) +
        (1 : CMatrix (Fin d)) ⊗ₖ casimirOp d n + (2 : ℂ) • headExchange d n := by
  have he : (∑ i : Fin d, ∑ _j : Fin d,
      single i i (1 : ℂ) ⊗ₖ (1 : CMatrix (Word d n))) =
      (d : ℂ) • (1 : CMatrix (Fin d × Word d n)) := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,← Finset.smul_sum,
      ← kronSumLeft,Matrix.sum_single_one,one_kronecker_one,Nat.cast_smul_eq_nsmul]
  rw [casimirOp,headExchangeSum]
  simp only [casimirStepTerm]
  change (∑ i : Fin d, ∑ j : Fin d,
      (single i i (1 : ℂ) ⊗ₖ (1 : CMatrix (Word d n)) +
       single i j (1 : ℂ) ⊗ₖ genUnit n j i +
      (single j i (1 : ℂ) ⊗ₖ genUnit n i j +
        (1 : CMatrix (Fin d)) ⊗ₖ (genUnit n i j * genUnit n j i))) : CMatrix (Fin d × Word d n)) = _
  simp only [Finset.sum_add_distrib]
  rw [he,Finset.sum_comm (f := fun i j : Fin d => single j i (1 : ℂ) ⊗ₖ genUnit n i j),
    casimirOp,kronSumRight]
  simp only [kronSumRight,two_smul]
  abel

theorem tailAction (A : CMatrix (Word d n)) (x : Word d (n+1) → ℂ) (i : Fin d) (u : Word d n) :
    (((1 : CMatrix (Fin d)) ⊗ₖ A) *ᵥ x) (i,u) = (A *ᵥ sliceAt x i) u := by
  simp [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    ite_mul,sliceAt]

end
end TrimmedKeyl487
