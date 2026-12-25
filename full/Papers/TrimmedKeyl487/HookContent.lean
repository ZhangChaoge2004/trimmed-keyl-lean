import Papers.TrimmedKeyl487.WordMatrix

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d n b : ℕ} (a : Diagram d n)

theorem boxDimCross (h : b ≤ d) :
    boxProduct b (rows a) * (sectorDim a d : ℂ) =
      boxProduct d (rows a) * (sectorDim a b : ℂ) := by
  let j : Fin (multiplicity a) := ⟨0,multiplicityPos a⟩
  obtain ⟨w,hw⟩ := leadingExists (seedNonzero a j)
  obtain ⟨c,hc⟩ := coeffTraceScalar a j w
  have he (k : ℕ) (hk : k ≤ d) :
      boxProduct k (rows a) * seed a j w = c * sectorDim a k := by
    have ht := hc (frame hk) (frameIso hk)
    rw [contentTrace _ _ (frameIso hk),contentLeading k (seedHighest a j) hw] at ht
    exact ht
  apply mul_right_cancel₀ hw.1
  rw [mul_right_comm,he b h,mul_right_comm (boxProduct d _),he d le_rfl]
  ring

def realBoxes (b : ℕ) (lam : Fin d → ℕ) :=
  ∏ i : Fin d, ∏ j ∈ Finset.range (lam i), ((b : ℝ) + j - i.val)

theorem realBoxesCast (b : ℕ) (lam : Fin d → ℕ) :
    (realBoxes b lam : ℂ) = boxProduct b lam := by
  simp only [realBoxes,boxProduct,Complex.ofReal_prod,Complex.ofReal_sub,
    Complex.ofReal_add,Complex.ofReal_natCast]

theorem boxDenomPositive (lam : Fin d → ℕ) : 0 < realBoxes d lam := by
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => sub_pos.mpr ?_
  exact lt_of_lt_of_le (show (i.val : ℝ) < d by exact_mod_cast i.isLt)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem boxDimReal (h : b ≤ d) :
    dimFraction b a = realBoxes b (rows a) / realBoxes d (rows a) := by
  have he : realBoxes b (rows a) * (sectorDim a d : ℝ) =
      realBoxes d (rows a) * (sectorDim a b : ℝ) := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul,Complex.ofReal_mul,realBoxesCast,realBoxesCast,
      Complex.ofReal_natCast,Complex.ofReal_natCast,boxDimCross a h]
  rw [dimFraction,div_eq_div_iff (Nat.cast_ne_zero.mpr (sectorDimensionPos a).ne')
    (boxDenomPositive _).ne',mul_comm]
  exact he.symm

theorem hookContentRatio (h : b ≤ d) :
    (sectorDim a b : ℝ) / sectorDim a d =
      ∏ i : Fin d, ∏ j ∈ Finset.range (rows a i),
        (((b : ℝ) + j - i.val) / ((d : ℝ) + j - i.val)) := by
  simp only [Finset.prod_div_distrib]
  exact boxDimReal a h

end
end TrimmedKeyl487
