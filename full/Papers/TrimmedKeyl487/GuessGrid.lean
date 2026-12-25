import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def gridRead (j : Fin m) : Fin 1 → ℝ := fun _ => -1+(2*(j.val:ℝ)+1)/m

theorem gridIndex (hm : 1 ≤ m) {u : ℝ} (hu : 0 ≤ u) (hb : u ≤ m) :
    ∃ j : Fin m, j.val ≤ u ∧ u ≤ (j.val:ℝ)+1 := by
  by_cases hl : ⌊u⌋₊ < m
  · exact ⟨⟨⌊u⌋₊,hl⟩,Nat.floor_le hu,(Nat.lt_floor_add_one u).le⟩
  have ha : (m:ℝ) ≤ u := (Nat.cast_le.mpr (le_of_not_gt hl)).trans (Nat.floor_le hu)
  refine ⟨⟨m-1,by omega⟩,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr (Nat.sub_le m 1)) ha
  change u ≤ ((m-1:ℕ):ℝ) + 1
  rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel]
  exact hb

theorem gridCovers (hm : 1 ≤ m) {x : ℝ} (hx : |x| ≤ 1) :
    ∃ j : Fin m, ∀ i : Fin 1, |gridRead j i - x| ≤ 1/(m:ℝ) := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  obtain ⟨j,hj,hk⟩ := gridIndex hm (u := (x+1)*m/2)
    (by nlinarith [mul_nonneg (show 0 ≤ x+1 by linarith) hp.le])
    (by nlinarith [mul_le_mul_of_nonneg_right hr hp.le])
  refine ⟨j,fun i => ?_⟩
  rw [gridRead,abs_le]
  constructor <;> field_simp <;> linarith

end
end TrimmedKeyl487
