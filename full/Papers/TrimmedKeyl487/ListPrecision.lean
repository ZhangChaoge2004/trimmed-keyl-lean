import Papers.TrimmedKeyl487.ListGeometry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace TrimmedKeyl487
variable {a k N : ℕ} {ε δ : ℝ}

theorem listLogSum (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    Real.log (2*a/δ) = Real.log 2 + Real.log a + Real.log (1/δ) ∧
    1 ≤ Real.log (1/δ) ∧ Real.log 2 ≤ 1 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hD : Real.log 3 ≤ Real.log (1/δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  refine ⟨?_,by linarith [Real.log_three_gt_d9],by linarith [Real.log_two_lt_d9]⟩
  rw [Real.log_div (by positivity) hd.ne',Real.log_mul (by norm_num) (by positivity),
    one_div,Real.log_inv,sub_eq_add_neg]

theorem smallListLog (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hl : Real.log a < 2*(k:ℝ)+1) (hk : k < 94) :
    Real.log a < 188 ∧ Real.log (2*a/δ) ≤ 190 * Real.log (1/δ) := by
  obtain ⟨h1,h2,h3⟩ := listLogSum ha hd hu
  have hk' : (k:ℝ) ≤ 93 := by exact_mod_cast (show k ≤ 93 by omega)
  constructor <;> linarith

theorem listPrecision (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) (he : 0 < ε)
    (hl : Real.log a < 2*(k:ℝ)+1) (hc : Real.log (1/δ)/ε^2 ≤ 300*N)
    (hb : 94 ≤ k → (1/10000:ℝ)*k/(100*(64*ε)^2) < N) :
    Real.log (2*a/δ) / ε^2 ≤ 10^12*N := by
  have hc' := (div_le_iff₀ (sq_pos_of_pos he)).mp hc
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sq_nonneg ε)
  apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
  rcases lt_or_ge k 94 with hk|hk
  · linarith only [(smallListLog ha hd hu hl hk).2,hc',hp]
  obtain ⟨h1,h2,h3⟩ := listLogSum ha hd hu
  have ht := (div_lt_iff₀ (by positivity)).mp (hb hk)
  linarith only [h1,h2,h3,ht,hl,hc',hp]

end TrimmedKeyl487
