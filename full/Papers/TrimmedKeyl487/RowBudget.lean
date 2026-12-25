import Papers.TrimmedKeyl487.FractionLog

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {f r n : ℕ}

def rowDivisors (f : ℕ) (mu : Fin r → ℕ) : ℝ :=
  ∑ i, (mu i : ℝ)^2 / ((f : ℝ) - i.val)

theorem rowDifferenceBound (k : r ≤ f) (mu : Fin r → ℕ) :
    rowDifference f mu ≤ rowDivisors f mu := by
  apply Finset.sum_le_sum
  intro i _
  have hi : (i.val : ℝ) < f := Nat.cast_lt.mpr (i.isLt.trans_le k)
  have hf : (0 : ℝ) < f := lt_of_le_of_lt (Nat.cast_nonneg _) hi
  calc
    _ ≤ ∑ _j ∈ Finset.range (mu i), (mu i : ℝ) / ((f : ℝ) - i.val) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      exact (hookLogDifference hf (show 0 < (f : ℝ) + (j - (i.val : ℝ)) by linarith)
        (Nat.cast_nonneg (mu i))).trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
          (sub_pos.mpr hi) (by linarith))
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,sq]

theorem rowDivisorsBound (hf : 0 < f) (hr : 2*r ≤ f) (mu : Fin r → ℕ) :
    rowDivisors f mu ≤ 2 / (f : ℝ) * ∑ i, (mu i : ℝ)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi : 2*(i.val : ℝ) ≤ f := by exact_mod_cast (show 2*i.val ≤ f by omega)
  have hpos : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  calc
    _ ≤ (mu i : ℝ)^2 / ((f : ℝ)/2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    _ = _ := by ring

theorem rowBoundChain (hf : 0 < f) (hr : 2*r ≤ f) (a : Diagram r n) :
    rowDifference f (rows a) ≤ rowDivisors f (rows a) ∧
    rowDivisors f (rows a) ≤ 2 / (f : ℝ) * ∑ i, (rows a i : ℝ)^2 ∧
    2 / (f : ℝ) * (∑ i, (rows a i : ℝ)^2) ≤ 2 / (f : ℝ) * casimirPairs (rows a) :=
  ⟨rowDifferenceBound (by omega) _,rowDivisorsBound hf hr _,
    mul_le_mul_of_nonneg_left (casimirDominates _ (rowsAntitone a)) (by positivity)⟩

theorem squareLogBudget (hf : 0 < f) (hr : 2*r ≤ f) (h : r ≤ 2*f) (a : Diagram r n)
    {I : ℝ} (hi : 1 ≤ I)
    (hu : I ≤ ((sectorDim (embeddedShape h a) (2*f) : ℝ) /
        sectorDim (embeddedShape h a) f)^2 * squareMax (embeddedShape h a) f) :
    Real.log I ≤ (2 / (f : ℝ)) * casimirPairs (rows a) := by
  have hl := Real.log_le_log (by linarith) hu
  rw [squareLogExact hf (by omega) h a] at hl
  obtain ⟨h₁,h₂,h₃⟩ := rowBoundChain hf hr a
  exact hl.trans (h₁.trans (h₂.trans h₃))

end
end TrimmedKeyl487
