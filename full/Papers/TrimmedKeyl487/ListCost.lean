import Papers.TrimmedKeyl487.PhysicalDecoder
import Papers.TrimmedKeyl487.CodePacking

open QIT MeasureTheory
namespace TrimmedKeyl487
variable {Y : Type} [MeasurableSpace Y] {m s d r a N : ℕ} {F ε δ : ℝ}

theorem listCostStrict (M : GeneralPOVM Y (Word d N))
    (hs : 0 < s) (hsm : s ≤ m) (hr : s ≤ r) (hf : (s:ℝ) ≤ F) (hd : s+m ≤ d)
    (ha : 1 ≤ a) (he : 0 < ε) (hu : ε ≤ 1/1024) (hδ : δ ≤ 1/3)
    (hk : 94 ≤ m*s) (hl : (↑(m*s):ℝ) ≤ Real.log a) (hm : fixedSuccess M r a F ε δ) :
    (1/10000:ℝ)*↑(m*s)/(100*(64*ε)^2) < N := by
  obtain ⟨hH,hHa,hbook,⟨C⟩⟩ := codePacking hs hsm (by omega) ha hl
  obtain ⟨E,hE⟩ := compressedBook M C hs hsm hr hf hd hH hHa he hu hδ hm
  by_contra! h
  have ht := (le_div_iff₀ (by positivity)).mp h
  have hn : (N:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100 := by linarith only [ht]
  exact hE.not_gt (strictDecoder E C hs hsm he hu hk hbook hn)

end TrimmedKeyl487
