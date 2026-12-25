import Papers.TrimmedKeyl487.TailBinomial

open QIT Matrix ProbabilityTheory MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem tailMarkov (v : PureVector (Option α)) {p t : ℝ} (hp : ‖v.amp none‖^2 = 1-p)
    (ht : 0 < t) (n : ℕ) : excitationTail v n ⌊t⌋₊ ≤ n*p/t := by
  rw [le_div_iff₀ ht,← excitationMean v hp,excitationTail,excitationAvg,excitationAvg,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  split
  · rename_i hw
    rw [one_mul]
    exact (Nat.lt_of_floor_lt hw).le
  · rw [zero_mul]
    exact Nat.cast_nonneg _

def trimCount (k : ℕ) := ⌊(1/10000:ℝ) * k⌋₊

def levelChance {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/1024) : Set.Icc (0:ℝ) 1 :=
  ⟨(64*ε)^2,sq_nonneg _,by
    have : 64*ε ≤ 1 := by linarith
    nlinarith⟩

theorem levelTail {m s : ℕ} {ε : ℝ} (hs : 0 < s) (hsm : s ≤ m)
    (he : 0 < ε) (hu : ε ≤ 1/1024) (x : SignWord m s) (n : ℕ)
    (hn : (n:ℝ)*(64*ε)^2 ≤ (1/10000:ℝ)*↑(m*s)/100) :
    let v := levelKet hs hsm he hu x
    let h := trimCount (m*s)
    let P := lowProjector (ExcitedIndex m s) n h
    let b := (binomial n (levelChance he hu)).real (Set.Ici (h+1))
    ‖WithLp.toLp 2 ((1-P) *ᵥ (v.tensorPower n).amp)‖^2 = b ∧
      b ≤ (n:ℝ)*(64*ε)^2 / ((1/10000:ℝ)*↑(m*s)) ∧
      (n:ℝ)*(64*ε)^2 / ((1/10000:ℝ)*↑(m*s)) ≤ 1/100 := by
  dsimp only
  have hp := levelZeroMass hs hsm he hu x
  have hm : 0 < m := lt_of_lt_of_le hs hsm
  have ht : (0:ℝ) < (1/10000:ℝ)*↑(m*s) := by positivity
  rw [highNorm,← tailBinomial _ (levelChance he hu) hp]
  refine ⟨rfl,tailMarkov _ hp ht n,(div_le_iff₀ ht).mpr ?_⟩
  linarith

end
end TrimmedKeyl487
