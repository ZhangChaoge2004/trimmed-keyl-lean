import Papers.TrimmedKeyl487.RSKCompareSum

namespace TrimmedKeyl487
open scoped Classical
variable {d n ℓ : ℕ} {c : Composition ℓ}

theorem rskWordTailStrict (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n v : ℕ) (hv : 0 < v) :
    rskProb p (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) (cutoff d n)) <
      (4/7 : ℝ) * (1/8 : ℝ)^v := by
  by_cases h : d ≤ cutoff d n ∨ n < v
  · rw [rskEmptyTail p hv h]
    positivity
  push Not at h
  rw [← rskTailSeries]
  exact (rskLossUpper p hp hn n _ v hv).trans_lt
    (rskCompareSum hv h.2 (rskCutoffStrict h.1))

theorem rskWordTail (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (n v : ℕ) (hv : 0 < v) :
    rskProb p (fun w : Fin n → Fin d => v ≤ loss (rskDiagram w) (cutoff d n)) ≤
      (1/8 : ℝ)^v :=
  (rskWordTailStrict p hp hn n v hv).le.trans (rskTailConstant v)

end TrimmedKeyl487
