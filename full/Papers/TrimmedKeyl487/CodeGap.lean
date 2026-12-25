import Papers.TrimmedKeyl487.CodeState

open Matrix QIT
namespace TrimmedKeyl487
noncomputable section
variable {m s H k : ℕ} {ε : ℝ}

theorem codeScale (he : 0 < ε) (hu : ε ≤ 1/1024) :
    0 < 64*ε ∧ 64*ε ≤ 1/16 ∧ (64*ε)^2 ≤ 1 ∧
      2*ε < 6*ε ∧ 6*ε < 64*ε*Real.sqrt (1-(64*ε)^2)/10 := by
  have ha : 0 < 64*ε := by positivity
  have hb : 64*ε ≤ 1/16 := by linarith
  have hc := mul_self_le_mul_self ha.le hb
  have hh : (31:ℝ)/32 ≤ Real.sqrt (1-(64*ε)^2) := by
    apply (Real.le_sqrt (by norm_num) (by nlinarith)).mpr
    nlinarith
  exact ⟨ha,hb,by nlinarith,by linarith,by nlinarith [mul_le_mul_of_nonneg_left hh he.le]⟩

theorem codeGap (C : MatrixBook m s H) (hs : 0 < s) (hsm : s ≤ m)
    (he : 0 < ε) {i j : Fin H} (hij : i ≠ j) :
    64*ε*Real.sqrt (1-(64*ε)^2)/10 ≤
      (codeState (64*ε) (C.word i) * codeQuery (C.word i)).trace.re -
      (codeState (64*ε) (C.word i) * codeQuery (C.word j)).trace.re := by
  rw [codeRead hs,codeRead hs,Complex.ofReal_re,Complex.ofReal_re,
    signSelf (hs.trans_le hsm),← mul_sub]
  have hh : (s:ℝ)/2 ≤ s - ((signMat (C.word j))ᵀ * signMat (C.word i)).trace := by
    linarith only [C.cross j i hij.symm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by positivity))
  exact le_of_eq (by field_simp; ring)

theorem bookAtLeastTwo (hk : 94 ≤ k) : 2 ≤ bookSize k := by
  have h : (94:ℝ) ≤ k := by exact_mod_cast hk
  apply Nat.le_floor
  rw [Nat.cast_ofNat]
  exact Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by linarith))

theorem codeMaxGap (C : MatrixBook m s H) (hs : 0 < s) (hsm : s ≤ m) (hH : 2 ≤ H)
    (he : 0 < ε) (i : Fin H) :
    ∃ j : Fin H, j ≠ i ∧
      (∀ l, l ≠ i → (codeState (64*ε) (C.word i) * codeQuery (C.word l)).trace.re ≤
        (codeState (64*ε) (C.word i) * codeQuery (C.word j)).trace.re) ∧
      64*ε*Real.sqrt (1-(64*ε)^2)/10 ≤
        (codeState (64*ε) (C.word i) * codeQuery (C.word i)).trace.re -
        (codeState (64*ε) (C.word i) * codeQuery (C.word j)).trace.re := by
  have hS : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos,Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image (Finset.univ.erase i)
    (fun l => (codeState (64*ε) (C.word i) * codeQuery (C.word l)).trace.re) hS
  have hji := (Finset.mem_erase.mp hj).1
  exact ⟨j,hji,fun l hl => hmax l (Finset.mem_erase.mpr ⟨hl,Finset.mem_univ _⟩),
    codeGap C hs hsm he hji.symm⟩

end
end TrimmedKeyl487
