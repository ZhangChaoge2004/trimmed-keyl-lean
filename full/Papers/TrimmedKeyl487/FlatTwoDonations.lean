import Papers.TrimmedKeyl487.GradientRow
import Papers.TrimmedKeyl487.DonationShift
import Papers.TrimmedKeyl487.PauliLetter

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem flatTwoDonations (hn : 0 < n) :
    donationReal (d:=2) (flatTwo n) 0 = n + 1 ∧
    donationReal (d:=2) (flatTwo n) 1 = -1 := by
  have h := (lastDonation (d:=2) (flatTwo n) 1 (by decide)).1
  rw [flatTwoRows hn,Nat.cast_one] at h
  have h1 := h (by decide)
  have hl := donationRealSum (d:=2) (flatTwo n)
  rw [Fin.sum_univ_two,h1] at hl
  have hc : (∑ b, (flatTwo n b).val) = n := by simp [flatTwo]
  rw [hc] at hl
  exact ⟨by linarith,h1⟩

theorem swapLetterNorm : ‖pauliLetter 1‖ = 1 := by
  apply CStarRing.norm_of_mem_unitary
  rw [Unitary.mem_iff,show star (pauliLetter 1) = pauliLetter 1 from (pauliHerm _).eq,
    pauliSquared]
  exact ⟨rfl,rfl⟩

end
end TrimmedKeyl487
