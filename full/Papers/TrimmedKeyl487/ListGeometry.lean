import Papers.TrimmedKeyl487.ListCapacity

namespace TrimmedKeyl487
variable {d r a t : ℕ} {F : ℝ}

theorem listBox (hd : 2 ≤ d) (hr : 1 ≤ r) (hF : 1 ≤ F)
    (ht : t ≤ d/2 * listCap d r F) :
    1 ≤ listCols d t ∧ (listCols d t ≤ listRows d t ↔ 1 ≤ t) ∧
    listCols d t ≤ r ∧ (listCols d t : ℝ) ≤ F ∧
    listCols d t + listRows d t ≤ d ∧
    t ≤ 2 * (listRows d t * listCols d t) ∧ listRows d t * listCols d t ≤ t := by
  unfold listCols listRows
  by_cases h : t ≤ d/2
  · simp only [h,↓reduceIte,Nat.cast_one,mul_one]
    exact ⟨le_rfl,trivial,hr,hF,by omega,by omega,le_rfl⟩
  simp only [h,↓reduceIte]
  have hb : 0 < d/2 := by omega
  have hc : t / (d/2) ≤ listCap d r F := by
    exact (Nat.div_le_div_right ht).trans (le_of_eq (Nat.mul_div_cancel_left _ hb))
  obtain ⟨h1,h2,h3⟩ := (le_min_iff.mp hc).imp_right le_min_iff.mp
  have hp := (Nat.le_div_iff_mul_le hb).mpr (show 1*(d/2) ≤ t by omega)
  have hq : d/2 ≤ d/2*(t/(d/2)) := Nat.le_mul_of_pos_right _ hp
  have he := Nat.mod_add_div t (d/2)
  have hm := Nat.mod_lt t hb
  exact ⟨hp,iff_of_true h1 (by omega),h2,(Nat.le_floor_iff (by linarith)).mp h3,
    by omega,by omega,by omega⟩

theorem listGeometry (hd : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F)
    (hFd : F ≤ d) (hL : Real.log (2*a) ≤ (1/9:ℝ)*d*min (r:ℝ) F) :
    ∃ m s : ℕ, 1 ≤ s ∧ (s ≤ m ↔ 1 ≤ ⌊Real.log a⌋₊) ∧
      s ≤ r ∧ (s:ℝ) ≤ F ∧ s+m ≤ d ∧
      ↑(m*s) ≤ Real.log a ∧ Real.log a < 2*↑(m*s) + 1 := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  let t := listSize d r a F
  have ht : t = ⌊Real.log a⌋₊ := listSizeEq hd hr ha hF hFd hL
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := listBox hd hr hF
    (show t ≤ d/2 * listCap d r F from min_le_right _ _)
  refine ⟨_,_,h1,ht ▸ h2,h3,h4,h5,?_,?_⟩
  · exact (Nat.cast_le.mpr h7).trans (ht ▸ Nat.floor_le (Real.log_nonneg ha'))
  · have ht' : Real.log a < (t:ℝ)+1 := by rw [ht]; exact Nat.lt_floor_add_one _
    have h6' := Nat.cast_le (α := ℝ) |>.mpr h6
    rw [Nat.cast_mul,Nat.cast_ofNat] at h6'
    linarith

end TrimmedKeyl487
