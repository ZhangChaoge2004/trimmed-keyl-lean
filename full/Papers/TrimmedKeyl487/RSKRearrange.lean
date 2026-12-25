import Papers.TrimmedKeyl487.RSKDiagonalInjective
import Mathlib.Algebra.Order.Rearrangement

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskRearrange {m : ℕ} {u : Fin m → Fin d} (hu : StrictMono u)
    (σ : Equiv.Perm (Fin m)) :
    (∑ i, i.val * (u (σ i)).val) ≤ ∑ i, i.val * (u i).val := by
  have hf : StrictMono (fun i : Fin m => i.val) := fun _ _ h => h
  have hg : StrictMono (fun i => (u i).val) := fun _ _ h => hu h
  exact (hf.monotone.monovary hg.monotone).sum_mul_comp_perm_le_sum_mul (σ := σ)

theorem rskRearrangeStrict {m : ℕ} {u : Fin m → Fin d} (hu : StrictMono u)
    (σ : Equiv.Perm (Fin m)) (hs : σ ≠ 1) :
    (∑ i, i.val * (u (σ i)).val) < ∑ i, i.val * (u i).val := by
  let f := fun i : Fin m => i.val
  let g := fun i => (u i).val
  have hf : StrictMono f := fun _ _ h => h
  have hg : StrictMono g := fun _ _ h => hu h
  apply ((hf.monotone.monovary hg.monotone).sum_mul_comp_perm_lt_sum_mul_iff (σ := σ)).mpr
  intro h
  have hm : Monotone (g ∘ σ) := hf.trans_monovary (monovary_comm.mp h)
  have hsm := hm.strictMono_of_injective (hg.injective.comp σ.injective)
  have hσ : StrictMono σ := fun _ _ hij => hg.lt_iff_lt.mp (hsm hij)
  exact hs (Equiv.ext fun i => congrFun hσ.eq_id i)

end TrimmedKeyl487
