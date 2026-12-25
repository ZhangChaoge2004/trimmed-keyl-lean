import QIT.Symmetry.SymmetricSubspace
import QIT.Util.TensorPower

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder

namespace TrimmedKeyl487

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem copiesEntry (X : CMatrix ι) (n : ℕ) (x y : TensorPower ι n) :
    tensorPowMatrix X n x y =
      ∏ i, X (tensorPowerEquiv n x i) (tensorPowerEquiv n y i) := by
  have h := congrArg (fun M : CMatrix (Fin n → ι) =>
    M (tensorPowerEquiv n x) (tensorPowerEquiv n y))
    (matReindex_tensorPowerEquiv_tensorPowMatrix X n)
  simpa only [WireFam.matReindex_apply, Equiv.symm_apply_apply, tensorPowMatrixPi_apply] using h

/-- U7、B58。对任意单副本矩阵，包括奇异输入。 -/
theorem permutationCopies (X : CMatrix ι) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    Commute (permutationMatrix (a := ι) n σ) (tensorPowMatrix X n) := by
  have h : (permutationChannel (a := ι) n σ).map (tensorPowMatrix X n) =
      tensorPowMatrix X n := by
    ext x y
    rw [permutationChannel_map_apply, copiesEntry, copiesEntry,
      tensorPowerEquiv_permEquiv, tensorPowerEquiv_permEquiv]
    exact Equiv.prod_comp σ.symm (fun i => X (tensorPowerEquiv n x i) (tensorPowerEquiv n y i))
  rw [permutationChannel_map] at h
  have h' := congrArg (· * permutationMatrix (a := ι) n σ) h
  rw [Matrix.mul_assoc _ (permutationMatrix (a := ι) n σ).conjTranspose,
    permutationMatrix_conjTranspose_mul_self, Matrix.mul_one] at h'
  exact h'

theorem permutationSumCopies (X : CMatrix ι) (n : ℕ) (c : Equiv.Perm (Fin n) → ℂ) :
    Commute (∑ σ, c σ • permutationMatrix (a := ι) n σ) (tensorPowMatrix X n) := by
  show _ * _ = _ * _
  rw [Matrix.sum_mul, Matrix.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => ((permutationCopies X n σ).smul_left (c σ)).eq

theorem symmetricCopies (X : CMatrix ι) (n : ℕ) :
    Commute (symmetricProjectionMatrix (a := ι) n) (tensorPowMatrix X n) := by
  rw [symmetricProjectionMatrix_eq_perm_average]
  exact (show Commute (∑ σ, permutationMatrix (a := ι) n σ) (tensorPowMatrix X n) by
    simpa only [one_smul] using permutationSumCopies X n (fun _ => 1)).smul_left _

theorem compressedEffect {κ : Type} [Fintype κ] {E P : CMatrix κ}
    (he : E.PosSemidef) (hp : P.IsHermitian) : (P * E * P).PosSemidef := by
  simpa only [hp.eq] using he.mul_mul_conjTranspose_same P

theorem refinedTrace {κ : Type} [Fintype κ] (E D P : CMatrix κ)
    (hp : P * P = P) (hc : Commute P D) :
    (P * E * P * D).trace = (E * D * P).trace := by
  rw [Matrix.mul_assoc (P * E), hc.eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc P E, trace_mul_cycle, hp, trace_mul_comm]

/-- B58。效应可取任意可测事件，投影需另证其来源。 -/
theorem refinementOfPermutationSum {α : Type} [Fintype α] (X : CMatrix ι) (n : ℕ)
    (E : CMatrix (TensorPower ι n)) (P : α → CMatrix (TensorPower ι n))
    (hspan : ∀ a, ∃ c : Equiv.Perm (Fin n) → ℂ, P a = ∑ σ, c σ • permutationMatrix n σ)
    (hid : ∀ a, P a * P a = P a) (hall : ∑ a, P a = 1) :
    (∑ a, (P a * E * P a * tensorPowMatrix X n).trace) = (E * tensorPowMatrix X n).trace := by
  have hc (a) : Commute (P a) (tensorPowMatrix X n) := by
    obtain ⟨c, e⟩ := hspan a
    rw [e]
    exact permutationSumCopies X n c
  simp_rw [fun a => refinedTrace E _ (P a) (hid a) (hc a)]
  rw [← trace_sum, ← Matrix.mul_sum, hall, Matrix.mul_one]

theorem symmetricRefinement (X : CMatrix ι) (n : ℕ) (E : CMatrix (TensorPower ι n)) :
    let P := symmetricProjectionMatrix (a := ι) n
    (P * E * P * tensorPowMatrix X n).trace +
      ((1-P) * E * (1-P) * tensorPowMatrix X n).trace = (E * tensorPowMatrix X n).trace := by
  dsimp only
  have hc := symmetricCopies X n
  rw [refinedTrace E _ _ (symmetricProjectionMatrix_idempotent n) hc,
    refinedTrace E _ _ (symmetricProjectionMatrix_complement_idempotent n)
      ((Commute.one_left _).sub_left hc), ← trace_add, ← Matrix.mul_add,
    add_sub_cancel, Matrix.mul_one]

/-- 对纯输入，联合态在对称子空间上的投影等于原联合态。 -/
theorem symmetricPureCopies (v : ι → ℂ) (n : ℕ) :
    symmetricProjectionMatrix (a := ι) n * tensorPowMatrix (vecMulVec v (star v)) n =
      tensorPowMatrix (vecMulVec v (star v)) n := by
  have h (σ : Equiv.Perm (Fin n)) :
      permutationMatrix (a := ι) n σ * tensorPowMatrix (vecMulVec v (star v)) n =
        tensorPowMatrix (vecMulVec v (star v)) n := by
    unfold permutationMatrix Equiv.Perm.permMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul]
    ext x y
    rw [submatrix_apply, copiesEntry, copiesEntry, tensorPowerEquiv_permEquiv]
    simp only [id_eq, vecMulVec_apply, Finset.prod_mul_distrib]
    exact congrArg (· * ∏ i, star v (tensorPowerEquiv n y i))
      (Equiv.prod_comp σ.symm fun i => v (tensorPowerEquiv n x i))
  rw [symmetricProjectionMatrix_eq_perm_average, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
    inv_smul_smul₀ (by exact_mod_cast Fintype.card_ne_zero)]

end
end TrimmedKeyl487
