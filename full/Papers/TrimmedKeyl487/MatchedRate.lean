import Papers.TrimmedKeyl487.ProtocolWitness

open QIT MeasureTheory TKBounds
namespace TrimmedKeyl487
noncomputable section
variable {d r M : ℕ} {F ε δ : ℝ}

theorem rateAtLeastOne (hM : 1 ≤ M) (hF : 0 ≤ F) (he : 0 < ε) (hu : ε ≤ 1)
    (hd : 0 < δ) (hl : δ ≤ 1/3) (r : ℕ) :
    1 ≤ rate r F (Real.log (2*M/δ)) ε := by
  obtain ⟨ha,hb⟩ := logSixBound hM hd hl
  have h1 := ha.trans hb
  have h0 := zero_lt_one.trans_le h1
  unfold rate
  refine le_add_of_le_of_nonneg ?_ (le_min (by positivity) (by positivity))
  rw [le_div_iff₀ (by positivity : 0 < ε^2)]
  nlinarith

theorem upperRateInteger [NeZero d] (r : ℕ) (hM : 1 ≤ M) (hF : 0 ≤ F) (he : 0 < ε)
    (hu : ε ≤ 1) (hd : 0 < δ) (hl : δ < 1) :
    let T := rate r F (Real.log (2*M/δ)) ε
    ∃ N : ℕ, 1 ≤ N ∧ 256*T ≤ N ∧ (N:ℝ) < 256*T+1 ∧
      fixedSuccess (trimmedPOVM d N) r M F ε δ := by
  intro T
  have hmr : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hL := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith : 1*δ < 2*(M:ℝ)))
  have hp : 0 < 256*T := by unfold T rate; positivity
  have hb : 256*T ≤ (⌈256*T⌉₊:ℝ) := Nat.le_ceil _
  have hn : 1 ≤ ⌈256*T⌉₊ := Nat.ceil_pos.mpr hp
  exact ⟨_,hn,hb,Nat.ceil_lt_add_one hp.le,upperFixed hn hM hF he hu hd hl hb⟩

theorem matchedRate [NeZero d] (hdim : 2 ≤ d) (hr : 1 ≤ r) (_hrd : r ≤ d) (hM : 1 ≤ M)
    (hF : 1 ≤ F) (hFd : F ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ)
    (hu : δ ≤ 1/3) (hL : Real.log (2*M) ≤ (1/9:ℝ)*d*min (r:ℝ) F) :
    let T := rate r F (Real.log (2*M/δ)) ε
    (∃ N : ℕ, 1 ≤ N ∧ (N:ℝ) ≤ 257*T ∧ fixedSuccess (trimmedPOVM d N) r M F ε δ) ∧
    (∀ (N : ℕ) (Y : Type) [MeasurableSpace Y] (E : GeneralPOVM Y (Word d N)),
      fixedSuccess E r M F ε δ → lowerConstant*T ≤ N) := by
  have h1 : ε ≤ 1 := by linarith
  have hf := zero_le_one.trans hF
  obtain ⟨N,hn,_,hb,hp⟩ := upperRateInteger (d:=d) r hM hf he h1 hd (by linarith : δ < 1)
  exact ⟨⟨N,hn,by linarith [rateAtLeastOne hM hf he h1 hd hu r],hp⟩,
    fun _ _ _ E => lowerExplicit E hdim hr hM hF hFd he hs hd hu hL⟩

end
end TrimmedKeyl487
