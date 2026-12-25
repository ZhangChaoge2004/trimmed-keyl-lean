import Papers.TrimmedKeyl487.ListPrecision
import Papers.TrimmedKeyl487.ConfidenceBound

open QIT MeasureTheory
namespace TrimmedKeyl487
variable {Y : Type} [MeasurableSpace Y] {d r a N : ℕ} {F ε δ : ℝ}

theorem precisionCases (M : GeneralPOVM Y (Word d N))
    (hdim : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hFd : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hL : Real.log (2*a) ≤ (1/9:ℝ)*d*min (r:ℝ) F) (hm : fixedSuccess M r a F ε δ) :
    Real.log (2*a/δ)/ε^2 ≤ 10^12*N ∨
    ∃ m s : ℕ, 1 ≤ s ∧ s ≤ m ∧ s ≤ r ∧ (s:ℝ) ≤ F ∧ s+m ≤ d ∧
      94 ≤ m*s ∧ ↑(m*s) ≤ Real.log a ∧ Real.log a < 2*↑(m*s) + 1 ∧
      (N:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100 := by
  obtain ⟨m,s,h1,h2,h3,h4,h5,h6,h7⟩ := listGeometry hdim hr ha hF hFd hL
  have hc := (confidenceBound M hdim hr ha hF he hs hd hu hm).2
  by_cases hk : 94 ≤ m*s
  · by_cases hb : (1/10000:ℝ)*↑(m*s)/(100*(64*ε)^2) < N
    · exact Or.inl (listPrecision ha hd hu he h7 hc (fun _ => hb))
    right
    have hpos : 1 ≤ ⌊Real.log a⌋₊ := by
      have hm' : (94:ℝ) ≤ ↑(m*s) := by exact_mod_cast hk
      exact Nat.le_floor (by push_cast; linarith)
    refine ⟨m,s,h1,h2.mpr hpos,h3,h4,h5,hk,h6,h7,?_⟩
    have hh := (le_div_iff₀ (by positivity)).mp (le_of_not_gt hb)
    linarith only [hh]
  exact Or.inl (listPrecision ha hd hu he h7 hc (fun h => (hk h).elim))

end TrimmedKeyl487
