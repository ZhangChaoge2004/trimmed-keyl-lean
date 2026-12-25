import Papers.TrimmedKeyl487.Doubled
import Mathlib.Order.Interval.Finset.Fin

open scoped BigOperators
namespace TrimmedKeyl487

noncomputable def hookLog (f x : ℝ) : ℝ := Real.log ((2*f+x)/(f+x))

/-- 复用初稿的单格比较，原文中的格内容以零起始行列计算。 -/
theorem hookLogDifference {f x s : ℝ} (hf : 0 < f) (hx : 0 < f+x) (hs : 0 ≤ s) :
    hookLog f x - hookLog f (x+s) ≤ s/(f+x) := by
  have h2 : 0 < 2*f+x := by linarith
  have hx' : 0 < f+(x+s) := by linarith
  have h2' : 0 < 2*f+(x+s) := by linarith
  have hratio : (2*f+x)/(f+x) / ((2*f+(x+s))/(f+(x+s))) =
      1 + f*s/((f+x)*(2*f+(x+s))) := by field_simp; ring
  unfold hookLog
  rw [← Real.log_div (div_pos h2 hx).ne' (div_pos h2' hx').ne',hratio]
  have hnon := div_nonneg (mul_nonneg hf.le hs) (mul_pos hx h2').le
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+f*s/((f+x)*(2*f+(x+s))) by linarith)
  have hfrac : f*s/((f+x)*(2*f+(x+s))) ≤ s/(f+x) := by
    apply (div_le_div_iff₀ (mul_pos hx h2') hx).mpr
    nlinarith only [mul_nonneg (mul_nonneg hs hx.le) (show 0 ≤ 2*f+(x+s)-f by linarith)]
  linarith

noncomputable def casimirPairs {R : ℕ} (rows : Fin R → ℕ) : ℝ :=
  (∑ i, (rows i : ℝ)^2) + ∑ i, ∑ j, if i < j then (rows i : ℝ)-rows j else 0

/-- 行 i 与列 j 都从 0 起，此时格内容为 j−i。 -/
theorem schurHookBudget {R : ℕ} (f : ℝ) (rows : Fin R → ℕ) (hf : 0 < f)
    (hRf : (R:ℝ) ≤ f/2) (hrows : Antitone rows) :
    (∑ i, ∑ j ∈ Finset.range (rows i),
       (hookLog f ((j:ℝ)-(i.val:ℝ)) - hookLog f (((j:ℝ)-(i.val:ℝ)) + rows i)))
      ≤ (2/f) * casimirPairs rows := by
  have hrow (i : Fin R) : (∑ j ∈ Finset.range (rows i),
        (hookLog f ((j:ℝ)-(i.val:ℝ)) - hookLog f (((j:ℝ)-(i.val:ℝ))+rows i)))
        ≤ (2/f)*(rows i:ℝ)^2 := by
    have hi : (i.val:ℝ) < R := by exact_mod_cast i.isLt
    calc
      _ ≤ ∑ _j ∈ Finset.range (rows i), (2/f)*(rows i:ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        have hd : f/2 ≤ f+((j:ℝ)-(i.val:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
        have hd0 : 0 < f+((j:ℝ)-(i.val:ℝ)) := by linarith
        apply (hookLogDifference hf hd0 (Nat.cast_nonneg (rows i))).trans
        apply (div_le_iff₀ hd0).mpr
        have hm := mul_le_mul_of_nonneg_left hd (show 0 ≤ (2/f)*(rows i:ℝ) by positivity)
        have hcancel : (2/f)*(rows i:ℝ)*(f/2) = rows i := by field_simp
        linarith only [hm,hcancel]
      _ = _ := by simp; ring
  have hpx : 0 ≤ ∑ i, ∑ j, if i < j then (rows i:ℝ)-rows j else 0 := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    by_cases h : i < j
    · simp [h, (show (rows j:ℝ) ≤ rows i by exact_mod_cast hrows h.le)]
    · simp [h]
  calc
    _ ≤ ∑ i, (2/f)*(rows i:ℝ)^2 := Finset.sum_le_sum (fun i _ => hrow i)
    _ = (2/f)*∑ i, (rows i:ℝ)^2 := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold casimirPairs; linarith only [hpx]) (by positivity)

theorem casimirClosedForm {R : ℕ} (rows : Fin R → ℕ) :
    casimirPairs rows = ∑ i, (rows i:ℝ)*((rows i:ℝ)+(R:ℝ)-1-2*(i.val:ℝ)) := by
  have upper (i : Fin R) : (∑ j : Fin R, if i<j then (rows i:ℝ) else 0) =
      ((R:ℝ)-1-i.val)*(rows i) := by
    have hset : Finset.univ.filter (fun j => i<j) = Finset.Ioi i := by ext j; simp
    rw [← Finset.sum_filter, hset, Finset.sum_const, Fin.card_Ioi, nsmul_eq_mul,
      Nat.cast_sub (by have := i.isLt; omega), Nat.cast_sub (by have := i.isLt; omega)]
    norm_num
  have lower (i : Fin R) : (∑ j : Fin R, if j < i then (rows i:ℝ) else 0) = (i.val:ℝ)*(rows i) := by
    have hset : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext j; simp
    rw [← Finset.sum_filter, hset, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  have pair (i j : Fin R) : (if i<j then (rows i:ℝ)-rows j else 0) =
      (if i<j then (rows i:ℝ) else 0) - (if i<j then (rows j:ℝ) else 0) := by
    by_cases h : i<j <;> simp [h]
  simp only [casimirPairs, pair, Finset.sum_sub_distrib, upper]
  rw [Finset.sum_comm (f := fun i j : Fin R => if i<j then (rows j:ℝ) else 0)]
  simp_rw [lower]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem hookLogDerivative {f x : ℝ} (hf : 0 < f) (hx : 0 < f+x) :
    HasDerivAt (hookLog f) (-(f / ((f+x)*(2*f+x)))) x ∧
      0 < f / ((f+x)*(2*f+x)) ∧ f / ((f+x)*(2*f+x)) ≤ 1 / (f+x) := by
  have h2 : 0 < 2*f+x := by linarith
  have h := (((hasDerivAt_id' x).const_add (2*f)).div
    ((hasDerivAt_id' x).const_add f) hx.ne').log (div_pos h2 hx).ne'
  refine ⟨?_,by positivity,?_⟩
  · have he : -(f / ((f+x)*(2*f+x))) =
        (1 * (f+x) - (2*f+x) * 1) / (f+x)^2 / ((2*f+x)/(f+x)) := by
      field_simp
      ring
    rw [he]
    exact h
  · rw [div_le_div_iff₀ (mul_pos hx h2) hx]
    nlinarith [mul_pos hx hx]

theorem casimirDominates {d : ℕ} (lam : Fin d → ℕ) (hs : Antitone lam) :
    ∑ i, (lam i : ℝ)^2 ≤ casimirPairs lam := by
  apply le_add_of_nonneg_right
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · rename_i hij
    exact sub_nonneg.mpr (by exact_mod_cast hs hij.le)
  · exact le_rfl

end TrimmedKeyl487
