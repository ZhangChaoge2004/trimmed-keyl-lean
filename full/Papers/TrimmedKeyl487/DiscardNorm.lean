import Papers.TrimmedKeyl487.TailMarkov

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section

theorem discardNorm {m s : ℕ} {ε : ℝ} (hs : 0 < s) (hsm : s ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/1024) (x : SignWord m s) (n : ℕ)
    (hn : (n:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100) :
    ‖WithLp.toLp 2 ((1-lowProjector (ExcitedIndex m s) n (trimCount (m*s))) *ᵥ
      ((levelKet hs hsm he hu x).tensorPower n).amp)‖^2 ≤ 1/100 := by
  obtain ⟨eq,h₁,h₂⟩ := levelTail hs hsm he hu x n hn
  exact eq.trans_le (h₁.trans h₂)

end
end TrimmedKeyl487
