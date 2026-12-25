import Papers.TrimmedKeyl487.RSKExponentCost

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskStrictCost (t : RSKImage a) (σ : RSKPerms a) (hs : σ ≠ 1) :
    rskCost d (rskExponent t σ) < rskCost d (rskExponent t 1) := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hs
  rw [rskExponentCost,rskExponentCost]
  exact Finset.sum_lt_sum (fun i _ => rskRearrange (rskFlagStrict t i) (σ i))
    ⟨b,Finset.mem_univ _,rskRearrangeStrict (rskFlagStrict t b) (σ b) hb⟩

theorem rskUniqueExponent {t u : RSKImage a} {σ : RSKPerms a}
    (h : rskCost d (rskExponent u 1) ≤ rskCost d (rskExponent t 1))
    (he : rskExponent u σ = rskExponent t 1) : σ = 1 ∧ u = t := by
  have hs : σ = 1 := by
    by_contra hn
    exact (rskStrictCost u σ hn).not_ge (he.symm ▸ h)
  subst σ
  exact ⟨rfl,rskDiagonalInjective a he⟩

end TrimmedKeyl487
