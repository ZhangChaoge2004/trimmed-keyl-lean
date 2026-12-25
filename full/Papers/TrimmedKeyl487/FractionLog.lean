import Papers.TrimmedKeyl487.SquareDominance

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d f r n : ℕ}

def rowFactors (f : ℕ) (mu : Fin r → ℕ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.range (mu i), boxRatio f ((j : ℝ) - i.val)

def rowLogs (f : ℕ) (mu : Fin r → ℕ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.range (mu i), hookLog f ((j : ℝ) - i.val)

theorem fractionRows (a : Diagram (2*f) n) (mu : Fin r → ℕ) (h : r ≤ 2*f)
    (he : ∀ i, rows a (Fin.castLE h i) = mu i)
    (hz : ∀ i, r ≤ i.val → rows a i = 0) :
    dimFraction f a = rowFactors f mu := by
  rw [dimFraction,hookContentRatio a (show f ≤ 2*f by omega),rowFactors]
  symm
  refine Fintype.prod_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have hl : r ≤ i.val := le_of_not_gt fun hl => hi ⟨⟨i.val,hl⟩,rfl⟩
    simp [hz i hl]
  · intro i
    rw [he i]
    apply Finset.prod_congr rfl
    intro j _
    simp only [boxRatio,Fin.val_castLE,Nat.cast_mul,Nat.cast_ofNat,add_sub_assoc]

theorem ratioOnRows (k : r ≤ f) (i : Fin r) (j : ℕ) :
    0 < boxRatio f ((j : ℝ) - i.val) := by
  have hi : (i.val : ℝ) < f := Nat.cast_lt.mpr (i.isLt.trans_le k)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  unfold boxRatio
  exact div_pos (by linarith) (by linarith)

theorem rowFactorsPositive (k : r ≤ f) (mu : Fin r → ℕ) : 0 < rowFactors f mu :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ratioOnRows k i j

theorem rowFactorsLog (k : r ≤ f) (mu : Fin r → ℕ) :
    Real.log (rowFactors f mu) = - rowLogs f mu := by
  unfold rowFactors rowLogs
  rw [Real.log_prod (fun i _ => (Finset.prod_pos
    (fun j _ => ratioOnRows k i j)).ne'),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_prod (fun j _ => (ratioOnRows k i j).ne'),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [boxRatio,hookLog,← Real.log_inv,inv_div]

theorem embeddedRows (h : r ≤ d) (a : Diagram r n) (i : Fin r) :
    rows (embeddedShape h a) (Fin.castLE h i) = rows a i := by
  rw [projectedRow _ h (embeddedFits h a),embeddedInverse]

theorem embeddedFractions (h : r ≤ 2*f) (a : Diagram r n) :
    dimFraction f (embeddedShape h a) = rowFactors f (rows a) ∧
    dimFraction f (doubleDiagram (embeddedShape h a)) =
      rowFactors f (fun i => 2 * rows a i) := by
  have hz := distantRow _ (embeddedFits h a)
  refine ⟨fractionRows _ _ h (embeddedRows h a) hz,fractionRows _ _ h ?_ ?_⟩
  · intro i
    rw [doubleRows,embeddedRows]
  · intro i hi
    rw [doubleRows,hz i hi,mul_zero]

def rowDifference (f : ℕ) (mu : Fin r → ℕ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.range (mu i),
    (hookLog f ((j : ℝ) - i.val) - hookLog f (((j : ℝ) - i.val) + mu i))

theorem rowDifferenceDouble (f : ℕ) (mu : Fin r → ℕ) :
    2 * rowLogs f mu - rowLogs f (fun i => 2 * mu i) = rowDifference f mu := by
  unfold rowLogs rowDifference
  rw [Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  rw [two_mul (mu i),Finset.sum_range_add,Finset.sum_sub_distrib]
  have he (j : ℕ) : ((mu i + j : ℕ) : ℝ) - i.val = (j : ℝ) - i.val + mu i := by
    push_cast
    ring
  simp_rw [he]
  ring

theorem squareLogExact (hf : 0 < f) (k : r ≤ f) (h : r ≤ 2*f) (a : Diagram r n) :
    Real.log (((sectorDim (embeddedShape h a) (2*f) : ℝ) /
        sectorDim (embeddedShape h a) f)^2 * squareMax (embeddedShape h a) f) =
      rowDifference f (rows a) := by
  obtain ⟨ht,hs⟩ := embeddedFractions h a
  have he : (sectorDim (embeddedShape h a) (2*f) : ℝ) / sectorDim (embeddedShape h a) f =
      (rowFactors f (rows a))⁻¹ := by rw [← ht,dimFraction,inv_div]
  rw [he,squareMaxDouble hf,hs,Real.log_mul
    (pow_ne_zero _ (inv_ne_zero (rowFactorsPositive k _).ne')) (rowFactorsPositive k _).ne',
    Real.log_pow,Real.log_inv,rowFactorsLog k,rowFactorsLog k,neg_neg,Nat.cast_ofNat,
    ← sub_eq_add_neg,rowDifferenceDouble]

end
end TrimmedKeyl487
