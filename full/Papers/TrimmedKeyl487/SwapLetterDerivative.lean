import Papers.TrimmedKeyl487.FlatTwoDonations
import Papers.TrimmedKeyl487.ReadSelf

open QIT Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

theorem swapLetterDerivative (hn : 0 < n) :
    deriv (fun s => TKBounds.sectorRead (flatTwo n) (pauliLetter 1)
      (flagCurve (pauliHerm 1) 1 s)) 0 = 2 * ((n:ℝ) + 2) := by
  rw [readSquare (flatTwo n) (pauliHerm 1)]
  have hu : TKBounds.flagConjugate (pauliLetter 1) (1 : FlagUnitary 2).val = pauliLetter 1 := by
    simp [TKBounds.flagConjugate]
  have ha : pauliLetter 1 0 1 = 1 := rfl
  obtain ⟨h0,h1⟩ := flatTwoDonations hn
  simp only [hu]
  simp [Finset.sum_filter,Fin.sum_univ_two,h0,h1,ha]
  ring

theorem swapLetterEnvelope (hn : 0 < n) :
    gradientEnvelope (flatTwo n) (pauliLetter 1) 1 = (n:ℝ)+2 :=
  flatTwoEnvelope hn _ (pauliSquared 1) 1

end
end TrimmedKeyl487
