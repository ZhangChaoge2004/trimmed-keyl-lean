import Papers.TrimmedKeyl487.HeadSwap
import Mathlib.GroupTheory.Perm.Fin

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def tailPerm (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm (0,σ)

theorem tailPermZero (σ : Equiv.Perm (Fin n)) : tailPerm σ 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero _ _

theorem tailPermSucc (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    tailPerm σ i.succ = (σ i).succ := by
  rw [tailPerm,Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.swap_self]
  rfl

theorem insertPerm (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.decomposeFin.symm (p,σ) = Equiv.swap 0 p * tailPerm σ := by
  ext i
  cases i using Fin.cases with
  | zero => rw [Equiv.Perm.decomposeFin_symm_apply_zero,Equiv.Perm.mul_apply,
      tailPermZero,Equiv.swap_apply_left]
  | succ i => rw [Equiv.Perm.decomposeFin_symm_apply_succ,Equiv.Perm.mul_apply,tailPermSucc]

theorem tailSwap (i j : Fin n) :
    tailPerm (Equiv.swap i j) = Equiv.swap i.succ j.succ := by
  ext p
  cases p using Fin.cases with
  | zero => rw [tailPermZero,Equiv.swap_apply_of_ne_of_ne (Ne.symm i.succ_ne_zero)
      (Ne.symm j.succ_ne_zero)]
  | succ p =>
    rw [tailPermSucc]
    by_cases h : p = i
    · subst p; rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
    by_cases g : p = j
    · subst p; rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne h g,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_injective _ |>.ne h) (Fin.succ_injective _ |>.ne g)]

theorem tailCondition (σ : Equiv.Perm (Fin n)) (i j : Fin d) (x y : Word d n) :
    (∀ p, tensorPowerEquiv (n+1) (i,x) (tailPerm σ p) = tensorPowerEquiv (n+1) (j,y) p) ↔
      i = j ∧ ∀ k, tensorPowerEquiv n x (σ k) = tensorPowerEquiv n y k := by
  rw [Fin.forall_fin_succ,tailPermZero]
  simp_rw [tailPermSucc]
  rfl

theorem tailPlace (d : ℕ) (σ : Equiv.Perm (Fin n)) :
    placeAction d (tailPerm σ) = (1 : CMatrix (Fin d)) ⊗ₖ placeAction d σ := by
  apply Matrix.ext
  intro u v
  rw [placeEntry]
  obtain ⟨i,x⟩ := u
  obtain ⟨j,y⟩ := v
  change _ = (1 : CMatrix (Fin d)) i j * placeAction d σ x y
  rw [Matrix.one_apply,placeEntry]
  simp only [tailCondition,ite_mul,one_mul,zero_mul,ite_and]

def frontSwap (d : ℕ) (p : Fin (n+1)) : CMatrix (Fin d × Word d n) :=
  placeAction d (Equiv.swap 0 p)

theorem insertPlace (d : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    placeAction d (Equiv.Perm.decomposeFin.symm (p,σ)) =
      frontSwap d p * ((1 : CMatrix (Fin d)) ⊗ₖ placeAction d σ) := by
  rw [insertPerm,placeMul]
  exact congrArg (fun M : CMatrix (Fin d × Word d n) => frontSwap d p * M) (tailPlace d σ)

end
end TrimmedKeyl487
