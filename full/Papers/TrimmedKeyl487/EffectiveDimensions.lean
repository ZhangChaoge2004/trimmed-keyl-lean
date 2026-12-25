import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487

/-- 小 L 区间的两个寄存器维数。P=L/ε²；f=floor(F/2)，
    u=(fP)^(1/3)，R=floor(min(r,u))。fR≥P 足以支付独立查询的尾部。 -/
theorem effectiveDimensions {r F P : ℝ} (hr : 1 ≤ r) (hF : 1 ≤ F) (hP : 1 ≤ P)
    (hsmall : P ≤ F*min r F / 10^12) :
    ∃ (f R : ℕ) (u : ℝ), f = ⌊F/2⌋₊ ∧ u = (f*P)^(1/3:ℝ) ∧ R = ⌊min r u⌋₊ ∧
      2*(f:ℝ) ≤ F ∧ F ≤ 4*(f:ℝ) ∧ 1 ≤ R ∧ (R:ℝ) ≤ r ∧
      (R:ℝ) ≤ (f:ℝ)/2 ∧ 0 < u ∧ (R:ℝ) ≤ u ∧ min r u ≤ 2*(R:ℝ) ∧
      u^3 = f*P ∧ P ≤ f*R := by
  have hp0 : 0 < P := by linarith
  have hf0 : 0 ≤ F := by linarith
  have hPF : (10:ℝ)^12*P ≤ F*F := by
    nlinarith only [hsmall,mul_le_mul_of_nonneg_left (min_le_right r F) hf0]
  have hPr : (10:ℝ)^12*P ≤ F*r := by
    nlinarith only [hsmall,mul_le_mul_of_nonneg_left (min_le_left r F) hf0]
  have hF4 : 4 ≤ F := by
    by_contra! h
    nlinarith [mul_self_le_mul_self hf0 h.le]
  let f := ⌊F/2⌋₊
  have hff : (f:ℝ) ≤ F/2 := Nat.floor_le (by linarith)
  have hgap : F/2 < (f:ℝ)+1 := Nat.lt_floor_add_one _
  have hf : F ≤ 4*(f:ℝ) := by linarith
  have hf1 : 1 ≤ (f:ℝ) := by linarith
  let u := ((f:ℝ)*P)^(1/3:ℝ)
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hu3 : u^3 = f*P := by
    change (((f:ℝ)*P)^(1/3:ℝ))^3 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hu1 : 1 ≤ u := by
    apply (pow_le_pow_iff_left₀ (by norm_num) hu.le (by decide : 3 ≠ 0)).mp
    rw [hu3]
    nlinarith [mul_le_mul hf1 hP (by norm_num : (0:ℝ) ≤ 1) (by positivity : 0 ≤ (f:ℝ))]
  have hPf : 8*P ≤ (f:ℝ)^2 := by
    nlinarith only [mul_self_le_mul_self hf0 hf,hPF,hp0]
  have huf : u ≤ f/2 := by
    apply (pow_le_pow_iff_left₀ hu.le (by positivity) (by decide : 3 ≠ 0)).mp
    rw [hu3]
    nlinarith only [mul_le_mul_of_nonneg_right hPf (show 0 ≤ (f:ℝ) by positivity)]
  let v := min r u
  let R := ⌊v⌋₊
  have hv1 : 1 ≤ v := le_min hr hu1
  have hR1 : 1 ≤ R := (Nat.le_floor_iff (by linarith : 0 ≤ v)).mpr (by simpa using hv1)
  have hR0 : (1:ℝ) ≤ R := by exact_mod_cast hR1
  have hRv : (R:ℝ) ≤ v := Nat.floor_le (by linarith)
  have hfloor : v ≤ 2*(R:ℝ) := by linarith [Nat.lt_floor_add_one v]
  have hfr : 2*P ≤ (f:ℝ)*r := by
    nlinarith only [mul_le_mul_of_nonneg_right hf (show 0 ≤ r by linarith),hPr,hp0]
  have hfu : 2*P ≤ (f:ℝ)*u := by
    have hsq := mul_self_le_mul_self hu.le huf
    by_contra! h
    have hmul := mul_lt_mul_of_pos_right h (show 0 < (f:ℝ) by linarith)
    nlinarith only [hmul,hu3,mul_le_mul_of_nonneg_right hsq hu.le,
      mul_nonneg (sq_nonneg (f:ℝ)) hu.le]
  have hfv : 2*P ≤ (f:ℝ)*v := by
    rcases le_total r u with h | h
    · simpa [v,min_eq_left h] using hfr
    · simpa [v,min_eq_right h] using hfu
  refine ⟨f,R,u,rfl,rfl,rfl,by linarith,hf,hR1,hRv.trans (min_le_left _ _),
    (hRv.trans (min_le_right _ _)).trans huf,hu,hRv.trans (min_le_right _ _),hfloor,hu3,?_⟩
  nlinarith only [hfv,mul_le_mul_of_nonneg_left hfloor (show 0 ≤ (f:ℝ) by positivity)]

end TrimmedKeyl487
