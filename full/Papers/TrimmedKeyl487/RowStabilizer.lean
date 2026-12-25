import Papers.TrimmedKeyl487.Output
import Mathlib.LinearAlgebra.UnitaryGroup

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def rowStabilizer : Subgroup (FlagUnitary d) where
  carrier := {W | ∀ i j, TKBounds.rowsOfColumns h i ≠ TKBounds.rowsOfColumns h j →
    W.val i j = 0}
  one_mem' := by
    intro i j hn
    exact Matrix.one_apply_ne (fun hij => hn (congrArg _ hij))
  mul_mem' := by
    intro V W hv hw i j hn
    change (V.val * W.val) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : TKBounds.rowsOfColumns h i = TKBounds.rowsOfColumns h r
    · rw [hw r j (fun he => hn (hr.trans he)),mul_zero]
    · rw [hv i r hr,zero_mul]
  inv_mem' := by
    intro V hv i j hn
    change star (V.val j i) = 0
    rw [hv j i (Ne.symm hn),star_zero]

theorem stabilizerEntry {W : FlagUnitary d} (hw : W ∈ rowStabilizer h)
    (i j : Fin d) (hne : TKBounds.rowsOfColumns h i ≠ TKBounds.rowsOfColumns h j) :
    W.val i j = 0 := hw i j hne

theorem stabilizerPermutation (σ : Equiv.Perm (Fin d))
    (hs : ∀ i, TKBounds.rowsOfColumns h (σ i) = TKBounds.rowsOfColumns h i) :
    TKBounds.permFlagUnitary σ ∈ rowStabilizer h := by
  intro i j hn
  change (1 : CMatrix (Fin d)) i (σ j) = 0
  exact Matrix.one_apply_ne (fun he => hn (he.symm ▸ hs j))

end
end TrimmedKeyl487
