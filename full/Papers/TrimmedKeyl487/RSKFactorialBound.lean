import Papers.TrimmedKeyl487.RSKFactorialUnion
import Papers.TrimmedKeyl487.TallRatio
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskBlockPos (c : Composition ℓ) (i : Fin c.length) : 0 < (c.blocksFun i : ℝ) :=
  Nat.cast_pos.mpr (c.blocks_pos (c.blocksFun_mem_blocks i))

noncomputable def rskPowerRatio (n : ℕ) (c : Composition ℓ) : ℝ :=
  (n : ℝ)^ℓ / ∏ i, ((c.blocksFun i : ℝ) / exp 1) ^ (2 * c.blocksFun i)

theorem rskFactorialBound (n : ℕ) (c : Composition ℓ) :
    rskFactorialRatio n c ≤ rskPowerRatio n c := by
  have hu : (n.descFactorial ℓ : ℝ) ≤ (n : ℝ)^ℓ := by exact_mod_cast Nat.descFactorial_le_pow n ℓ
  unfold rskFactorialRatio rskPowerRatio
  refine div_le_div₀ (by positivity) hu ?_ ?_
  · exact Finset.prod_pos fun i _ => pow_pos (div_pos (rskBlockPos c i) (exp_pos _)) _
  · refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    rw [mul_comm 2,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (factorialLower _) _

end TrimmedKeyl487
