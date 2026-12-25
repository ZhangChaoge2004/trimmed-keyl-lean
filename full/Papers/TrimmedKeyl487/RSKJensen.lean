import Papers.TrimmedKeyl487.RSKExpRatio
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen

namespace TrimmedKeyl487
open scoped Classical
open Real
variable {ℓ : ℕ}

theorem rskJensen (c : Composition ℓ) (hl : 0 < ℓ) :
    (ℓ : ℝ) * log ((ℓ : ℝ) / c.length) ≤ rskLogSum c := by
  have hb : 0 < (c.length : ℝ) := Nat.cast_pos.mpr (c.length_pos_iff.mpr hl)
  have hw : (∑ _ : Fin c.length, (c.length : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hb.ne']
  have he := Real.convexOn_mul_log.map_sum_le (p := fun i => (c.blocksFun i : ℝ))
    (fun _ _ => (inv_pos.mpr hb).le) hw (fun i _ => (rskBlockPos c i).le)
  simp only [smul_eq_mul,← Finset.mul_sum,← Nat.cast_sum,c.sum_blocksFun] at he
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hb)
  rw [← mul_assoc,← div_eq_inv_mul]
  rw [← div_eq_inv_mul] at he
  exact he

end TrimmedKeyl487
