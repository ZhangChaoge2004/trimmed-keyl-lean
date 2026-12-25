import Papers.TrimmedKeyl487.CoeffOp

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d b r n : ℕ}

def wordMatrix (n : ℕ) (A : Matrix (Fin d) (Fin b) ℂ) : Matrix (Word d n) (Word b n) ℂ :=
  fun x y => ∏ i, A (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)

theorem wordMatrixSquare (n : ℕ) (X : CMatrix (Fin d)) :
    wordMatrix n X = tensorPowMatrix X n := by
  ext x y
  exact (copiesEntry X n x y).symm

theorem wordMatrixMul (n : ℕ) (A : Matrix (Fin d) (Fin b) ℂ) (B : Matrix (Fin b) (Fin r) ℂ) :
    wordMatrix n (A * B) = wordMatrix n A * wordMatrix n B := by
  ext x y
  let f (p : Fin n) (i : Fin b) :=
    A (tensorPowerEquiv n x p) i * B i (tensorPowerEquiv n y p)
  change (∏ p, ∑ i, f p i) = ∑ w, wordMatrix n A x w * wordMatrix n B w y
  rw [Fintype.prod_sum,← Equiv.sum_comp (tensorPowerEquiv (a := Fin b) n)]
  exact Finset.sum_congr rfl (fun w _ => Finset.prod_mul_distrib)

theorem wordMatrixStar (n : ℕ) (A : Matrix (Fin d) (Fin b) ℂ) :
    wordMatrix n Aᴴ = (wordMatrix n A)ᴴ := by
  ext x y
  simp only [conjTranspose_apply,wordMatrix,star_prod]

theorem wordMatrixIso (n : ℕ) {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (wordMatrix n J)ᴴ * wordMatrix n J = 1 := by
  rw [← wordMatrixStar,← wordMatrixMul,hj,wordMatrixSquare,tensorPowMatrix_one]

theorem wordMatrixProjector (n : ℕ) (J : Matrix (Fin d) (Fin b) ℂ) :
    tensorPowMatrix (J * Jᴴ) n = wordMatrix n J * (wordMatrix n J)ᴴ := by
  rw [← wordMatrixSquare,wordMatrixMul,wordMatrixStar]

theorem placeLeft (σ : Equiv.Perm (Fin n)) (A : Matrix (Word d n) (Word b n) ℂ)
    (x : Word d n) (y : Word b n) :
    (placeAction d σ * A) x y = A (permEquiv n σ⁻¹ x) y :=
  congrFun (permutationMatrix_mulVec n σ⁻¹ (A.col y)) x

theorem placeRight (σ : Equiv.Perm (Fin n)) (A : Matrix (Word d n) (Word b n) ℂ)
    (x : Word d n) (y : Word b n) :
    (A * placeAction b σ) x y = A x (permEquiv n σ y) := by
  have h := placeLeft σ⁻¹ Aᴴ y x
  rw [← placeStar,← conjTranspose_mul,conjTranspose_apply,inv_inv,conjTranspose_apply] at h
  exact star_injective h

theorem wordMatrixPlace (σ : Equiv.Perm (Fin n)) (J : Matrix (Fin d) (Fin b) ℂ) :
    placeAction d σ * wordMatrix n J = wordMatrix n J * placeAction b σ := by
  ext x y
  rw [placeLeft,placeRight]
  simp only [wordMatrix,tensorPowerEquiv_permEquiv,inv_inv]
  simpa only [Equiv.symm_apply_apply] using! Equiv.prod_comp σ
    (fun i => J (tensorPowerEquiv n x i) (tensorPowerEquiv n y (σ.symm i)))

theorem wordPlaceTrace (σ : Equiv.Perm (Fin n)) {J : Matrix (Fin d) (Fin b) ℂ} (hj : Jᴴ * J = 1) :
    (tensorPowMatrix (J * Jᴴ) n * placeAction d σ).trace = (placeAction b σ).trace := by
  rw [wordMatrixProjector,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,
    wordMatrixPlace,← Matrix.mul_assoc,wordMatrixIso _ hj,Matrix.one_mul]

theorem contentTrace (v : Word d n → ℂ) (w : Word d n) {J : Matrix (Fin d) (Fin b) ℂ}
    (hj : Jᴴ * J = 1) :
    (tensorPowMatrix (J * Jᴴ) n * coeffOp v w).trace = (contentOp b d n *ᵥ v) w := by
  rw [coeffOp,contentOp,Matrix.mul_sum,trace_sum,Matrix.sum_mulVec,Finset.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_smul,trace_smul,smul_mulVec,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    wordPlaceTrace σ hj,mul_comm]

end
end TrimmedKeyl487
