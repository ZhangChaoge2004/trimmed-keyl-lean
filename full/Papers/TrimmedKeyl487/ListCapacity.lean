import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace TrimmedKeyl487
noncomputable section

def listRows (d t : ℕ) := if t ≤ d/2 then t else d/2
def listCols (d t : ℕ) := if t ≤ d/2 then 1 else t/(d/2)
def listCap (d r : ℕ) (F : ℝ) := min (d/2) (min r ⌊F⌋₊)
def listSize (d r a : ℕ) (F : ℝ) :=
  min ⌊Real.log a⌋₊ (d/2 * listCap d r F)

variable {d r a : ℕ} {F : ℝ}

theorem listCapacity (hd : 2 ≤ d) (hr : 1 ≤ r) (hF : 1 ≤ F) (hFd : F ≤ d) :
    (d:ℝ)/3 ≤ (↑(d/2:ℕ):ℝ) ∧ F/2 ≤ (⌊F⌋₊:ℝ) ∧
    (1/9:ℝ)*d*min (r:ℝ) F ≤ (↑(d/2 * listCap d r F):ℝ) := by
  have hd' : d ≤ 3*(d/2) := by omega
  have hm : (d:ℝ)/3 ≤ (↑(d/2:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show d ≤ d/2*3 by omega)
  have h0 : (1:ℝ) ≤ ⌊F⌋₊ := by
    exact_mod_cast ((Nat.le_floor_iff (by linarith : 0 ≤ F)).mpr
      (by simpa using hF) : 1 ≤ ⌊F⌋₊)
  have hf : F/2 ≤ (⌊F⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one F]
  have hs : min (r:ℝ) F/3 ≤ (listCap d r F : ℝ) := by
    rw [listCap,Nat.cast_min,Nat.cast_min]
    have hh := min_le_right (r:ℝ) F
    have hk := min_le_left (r:ℝ) F
    refine le_min (by linarith) (le_min ?_ (by linarith))
    linarith [Nat.cast_nonneg (α := ℝ) r]
  refine ⟨hm,hf,?_⟩
  rw [Nat.cast_mul]
  have hF0 : 0 ≤ F := by linarith
  have hr0 : (1:ℝ) ≤ r := by exact_mod_cast hr
  linarith only [mul_le_mul hm hs (by positivity) (by positivity)]

theorem listSizeEq (hd : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hF : 1 ≤ F) (hFd : F ≤ d) (hL : Real.log (2*a) ≤ (1/9:ℝ)*d*min (r:ℝ) F) :
    listSize d r a F = ⌊Real.log a⌋₊ := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hl := Real.log_le_log (by linarith : 0 < (a:ℝ)) (by linarith : (a:ℝ) ≤ 2*a)
  apply min_eq_left
  exact_mod_cast (Nat.floor_le (Real.log_nonneg ha')).trans
    (hl.trans (hL.trans (listCapacity hd hr hF hFd).2.2))

theorem tinyList (ha : 1 ≤ a) (ha2 : a ≤ 2) :
    Real.log (2*a) ≤ (1/9:ℝ)*18*min (1:ℝ) 1 ∧
    listSize 18 1 a 1 = 0 ∧
    ¬ listCols 18 (listSize 18 1 a 1) ≤ listRows 18 (listSize 18 1 a 1) := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha2' : (a:ℝ) ≤ 2 := by exact_mod_cast ha2
  have hl := (Real.log_le_log (by linarith : 0 < (a:ℝ)) ha2').trans_lt Real.log_two_lt_d9
  have hs : ⌊Real.log a⌋₊ = 0 := by
    have h := (Nat.floor_lt (Real.log_nonneg ha')).mpr
      (by push_cast; linarith : Real.log a < ((1:ℕ):ℝ))
    omega
  have ht : listSize 18 1 a 1 = 0 := by simp [listSize,hs]
  refine ⟨?_,ht,?_⟩
  · rw [Real.log_mul (by norm_num) (by linarith),min_self]
    linarith [Real.log_two_lt_d9]
  · rw [ht]
    decide

end
end TrimmedKeyl487
