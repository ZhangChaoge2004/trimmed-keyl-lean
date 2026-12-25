import Papers.TrimmedKeyl487.CommonTarget

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {d M r : ℕ} [NeZero d] {F ε δ : ℝ}

theorem upperProtocolWitness (r : ℕ) (hm : 1 ≤ M) (hf : 0 ≤ F)
    (he : 0 < ε) (hu : ε ≤ 1) (hd : 0 < δ) (hl : δ < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n ∧
      fixedSuccess (trimmedPOVM d n) r M F ε δ := by
  let t := 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε
  let n := max 1 ⌈t⌉₊
  have hn : 1 ≤ n := le_max_left _ _
  have hb : t ≤ (n:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  exact ⟨n,hn,hb,upperFixed hn hm hf he hu hd hl hb⟩

theorem commonProtocolWitness (hdim : 2 ≤ d) (hr : 1 ≤ r) (hm : 1 ≤ M)
    (hf : 1 ≤ F) (hfd : F ≤ d) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hd : 0 < δ) (hl : δ ≤ 1/3)
    (hL : Real.log (2*M) ≤ (1/9:ℝ)*d*min (r:ℝ) F) :
    ∃ n : ℕ, 1 ≤ n ∧ fixedSuccess (trimmedPOVM d n) r M F ε δ ∧
      lowerConstant * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n := by
  obtain ⟨n,hn,_,h⟩ := upperProtocolWitness (d:=d) r hm (by linarith : 0 ≤ F) he
    (by linarith) hd (by linarith)
  exact ⟨n,hn,h,lowerExplicit _ hdim hr hm hf hfd he hu hd hl hL h⟩

theorem witnessExample :
    ∃ n : ℕ, 1 ≤ n ∧ fixedSuccess (trimmedPOVM 9 n) 1 1 1 (1/1024) (1/3) ∧
      lowerConstant * TKBounds.rate 1 1 (Real.log 6) (1/1024) ≤ n := by
  have hl : Real.log (2*(↑(1:ℕ):ℝ)) ≤ (1/9:ℝ)*(9:ℕ)*min (↑(1:ℕ):ℝ) 1 := by
    norm_num
    linarith [Real.log_two_lt_d9]
  have h := commonProtocolWitness (d:=9) (r:=1) (M:=1) (F:=1) (ε:=1/1024) (δ:=1/3)
    (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hl
  norm_num at h
  exact h

end
end TrimmedKeyl487
