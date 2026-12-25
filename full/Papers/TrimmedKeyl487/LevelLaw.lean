import Papers.TrimmedKeyl487.ExcitationMean
import Papers.TrimmedKeyl487.CompressedBook

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ} {ε : ℝ}

theorem levelZeroMass (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) : ‖(levelKet hs hsm he hu x).amp none‖ ^ 2 = 1-(64*ε)^2 := by
  change ‖(↑(Real.sqrt (1-(64*ε)^2)) : ℂ)‖ ^ 2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt]
  have h : 64*ε ≤ 1 := by linarith
  nlinarith

theorem levelBinomial (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) (n j : ℕ) :
    excitationProb (levelKet hs hsm he hu x) n j =
      (n.choose j : ℝ) * ((64*ε)^2)^j * (1-(64*ε)^2)^(n-j) :=
  excitationBinomial _ (levelZeroMass hs hsm he hu x) n j

theorem levelMean (hs : 0 < s) (hsm : s ≤ m) (he : 0 < ε) (hu : ε ≤ 1/1024)
    (x : SignWord m s) (n : ℕ) :
    excitationAvg (levelKet hs hsm he hu x) n Nat.cast = (n:ℝ) * (64*ε)^2 :=
  excitationMean _ (levelZeroMass hs hsm he hu x) n

end
end TrimmedKeyl487
