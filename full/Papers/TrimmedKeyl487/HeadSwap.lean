import Papers.TrimmedKeyl487.CasimirTrace

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

theorem placeEntry (σ : Equiv.Perm (Fin n)) (x y : Word d n) :
    placeAction d σ x y =
      if ∀ k, tensorPowerEquiv n x (σ k) = tensorPowerEquiv n y k then (1 : ℂ) else 0 := by
  have h := congrFun (permutationMatrix_mulVec n (σ⁻¹) (Pi.single y (1 : ℂ))) x
  rw [mulVec_single_one] at h
  have he : permEquiv n σ⁻¹ x = y ↔ ∀ k, tensorPowerEquiv n x (σ k) = tensorPowerEquiv n y k := by
    rw [← (tensorPowerEquiv n).injective.eq_iff,tensorPowerEquiv_permEquiv,inv_inv]
    exact funext_iff
  change placeAction d σ x y = (Pi.single y (1 : ℂ) : Word d n → ℂ) (permEquiv n σ⁻¹ x) at h
  rw [h,Pi.single_apply]
  simp only [he]

theorem genEntrySum (A : CMatrix (Fin d)) (x y : Word d n) :
    copyGenerator A n x y = ∑ k : Fin n,
      (∏ j ∈ Finset.univ.erase k, (1 : CMatrix (Fin d)) (tensorPowerEquiv n x j)
        (tensorPowerEquiv n y j)) * A (tensorPowerEquiv n x k) (tensorPowerEquiv n y k) := by
  have hf (i : Fin n) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t : ℂ => (1 + t • A) (tensorPowerEquiv n x i) (tensorPowerEquiv n y i))
        (A (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const
      (A (tensorPowerEquiv n x i) (tensorPowerEquiv n y i))).const_add
      ((1 : CMatrix (Fin d)) (tensorPowerEquiv n x i) (tensorPowerEquiv n y i)))
  have he := tensorEntryDeriv A n x y
  simp_rw [copiesEntry] at he
  have hp := HasDerivAt.fun_finsetProd hf
  simp only [zero_smul,add_zero,smul_eq_mul] at hp
  exact he.unique hp

theorem headSwapCondition (i j : Fin d) (x y : Word d n) (k : Fin n) :
    (∀ p, tensorPowerEquiv (n+1) (i,x) (Equiv.swap 0 k.succ p) =
      tensorPowerEquiv (n+1) (j,y) p) ↔
    (∀ p ∈ Finset.univ.erase k, tensorPowerEquiv n x p = tensorPowerEquiv n y p) ∧
      (j = tensorPowerEquiv n x k ∧ i = tensorPowerEquiv n y k) := by
  constructor
  · intro h
    refine ⟨fun p hp => ?_,?_,?_⟩
    · have hn : p.succ ≠ k.succ := fun e => (Finset.mem_erase.mp hp).1 (Fin.succ_injective _ e)
      have ht := h p.succ
      rw [Equiv.swap_apply_of_ne_of_ne p.succ_ne_zero hn] at ht
      exact ht
    · have ht := h 0
      rw [Equiv.swap_apply_left] at ht
      exact ht.symm
    · have ht := h k.succ
      rw [Equiv.swap_apply_right] at ht
      exact ht
  · rintro ⟨h,hj,hi⟩ p
    cases p using Fin.cases with
    | zero => rw [Equiv.swap_apply_left];exact hj.symm
    | succ p =>
      by_cases he : p = k
      · subst p
        rw [Equiv.swap_apply_right]
        exact hi
      have hn : p.succ ≠ k.succ := fun e => he (Fin.succ_injective _ e)
      rw [Equiv.swap_apply_of_ne_of_ne p.succ_ne_zero hn]
      exact h p (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)

theorem headSwapSum (d n : ℕ) :
    headExchange d n = ∑ k : Fin n, placeAction d (Equiv.swap (0 : Fin (n+1)) k.succ) := by
  symm
  apply Matrix.ext
  intro w z
  rw [Matrix.sum_apply]
  simp_rw [placeEntry]
  symm
  obtain ⟨i,x⟩ := w
  obtain ⟨j,y⟩ := z
  change genUnit n j i x y = _
  rw [genUnit,genEntrySum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.one_apply,Finset.prod_boole,single_apply,
    headSwapCondition,ite_mul,one_mul,zero_mul,ite_and]

end
end TrimmedKeyl487
