import Papers.TrimmedKeyl487.ListCost
import Papers.TrimmedKeyl487.SmallList

open QIT MeasureTheory
namespace TrimmedKeyl487
variable {Y : Type} [MeasurableSpace Y] {d r a N : ℕ} {F ε δ : ℝ}

theorem precisionBound (M : GeneralPOVM Y (Word d N))
    (hdim : 2 ≤ d) (hr : 1 ≤ r) (ha : 1 ≤ a) (hF : 1 ≤ F) (hFd : F ≤ d)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hL : Real.log (2*a) ≤ (1/9:ℝ)*d*min (r:ℝ) F) (hm : fixedSuccess M r a F ε δ) :
    Real.log (2*a/δ)/ε^2 ≤ 10^12*N := by
  rcases precisionCases M hdim hr ha hF hFd he hs hd hu hL hm with
    h | ⟨m,s,h1,h2,h3,h4,h5,hk,hl,_,hn⟩
  · exact h
  have ht := listCostStrict M h1 h2 h3 h4 h5 ha he hs hu hk hl hm
  have hh := (div_lt_iff₀ (by positivity)).mp ht
  linarith only [hh,hn]

end TrimmedKeyl487
