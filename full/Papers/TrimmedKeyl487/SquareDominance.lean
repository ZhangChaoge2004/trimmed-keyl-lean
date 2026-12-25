import Papers.TrimmedKeyl487.HookContent
import Papers.TrimmedKeyl487.UpMove

open QIT
namespace TrimmedKeyl487
noncomputable section
variable {d n f : ℕ}

theorem upRowCount {t s : Diagram d n} (h : upMove t s) :
    rowCount (heights s) ≤ rowCount (heights t) := by
  obtain ⟨mu,i,j,hij,_,ht,hs⟩ := h
  rw [rowCount,rowCount,heightsRows,heightsRows]
  apply Finset.card_le_card
  intro l hl
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have hx := (Finset.mem_filter.mp hl).2
  by_cases he : l = i
  · subst l
    apply lt_of_lt_of_le _ (rowsAntitone t hij.le)
    rw [ht]
    simp [addRow]
  · rw [hs] at hx
    simp only [addRow,ite_eq_right he,zero_add] at hx
    rw [ht,addRow]
    omega

def boxRatio (f : ℕ) (x : ℝ) := ((f : ℝ) + x) / (2 * (f : ℝ) + x)

theorem boxRatioStrict (hf : 0 < f) {x y : ℝ} (hx : -(f : ℝ) < x) (hy : x < y) :
    boxRatio f x < boxRatio f y := by
  have hp : (0 : ℝ) < f := by exact_mod_cast hf
  rw [boxRatio,boxRatio,div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_pos hp (sub_pos.mpr hy)]

theorem realBoxesAdd (b : ℕ) (mu : Fin d → ℕ) (i : Fin d) :
    realBoxes b (addRow mu i) = ((b : ℝ) + mu i - i.val) * realBoxes b mu := by
  apply Complex.ofReal_injective
  rw [realBoxesCast,boxProductAdd,Complex.ofReal_mul,realBoxesCast,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_natCast,
    Complex.ofReal_natCast]

def cornerContent (mu : Fin d → ℕ) (i : Fin d) : ℝ := (mu i : ℝ) - i.val

theorem fractionAdd (t : Diagram (2*f) n) (mu : Fin (2*f) → ℕ) (i : Fin (2*f))
    (ht : rows t = addRow mu i) :
    dimFraction f t = boxRatio f (cornerContent mu i) *
      (realBoxes f mu / realBoxes (2*f) mu) := by
  rw [boxDimReal t (by omega),ht,realBoxesAdd,realBoxesAdd,mul_div_mul_comm,
    boxRatio,cornerContent,Nat.cast_mul,Nat.cast_ofNat,add_sub_assoc,add_sub_assoc]

theorem cornerHigher (mu : Fin d → ℕ) (i j : Fin d) (hij : i < j)
    (hmu : Antitone mu) : cornerContent mu j < cornerContent mu i := by
  unfold cornerContent
  have h₁ : (mu j : ℝ) ≤ mu i := Nat.cast_le.mpr (hmu hij.le)
  have h₂ : (i.val : ℝ) < j.val := Nat.cast_lt.mpr hij
  linarith

theorem cornerSupported (t : Diagram d n) (mu : Fin d → ℕ) (j : Fin d)
    (ht : rows t = addRow mu j) (hp : 0 < sectorDim t f) :
    -(f : ℝ) < cornerContent mu j := by
  have h : j.val < f := by
    by_contra! he
    have hz := distantRow t ((gridFitsIff t f).mpr ((sectorDimPositive t f).mp hp)) j he
    simp [ht,addRow] at hz
  have hj : (j.val : ℝ) < f := by exact_mod_cast h
  unfold cornerContent
  linarith [Nat.cast_nonneg (α := ℝ) (mu j)]

theorem fractionUpStrict {t s : Diagram (2*f) n} (hf : 0 < f) (h : upMove t s)
    (hp : 0 < sectorDim t f) : dimFraction f t < dimFraction f s := by
  obtain ⟨mu,i,j,hij,hmu,ht,hs⟩ := h
  have hlow := cornerSupported t mu j ht hp
  have hmore := boxRatioStrict hf hlow (cornerHigher mu i j hij hmu)
  have hd : 0 < dimFraction f t :=
    div_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (sectorDimensionPos t))
  rw [fractionAdd t mu j ht] at hd ⊢
  rw [fractionAdd s mu i hs]
  have hq : 0 < boxRatio f (cornerContent mu j) := by
    unfold boxRatio
    have hf' : (0 : ℝ) < f := by exact_mod_cast hf
    exact div_pos (by linarith) (by linarith)
  exact mul_lt_mul_of_pos_right hmore (pos_of_mul_pos_right hd hq.le)

theorem fractionDominance (hf : 0 < f) (t u : Diagram (2*f) n) (h : dominatedBy t u) :
    dimFraction f t ≤ dimFraction f u := by
  by_cases htu : t = u
  · exact le_of_eq (congrArg (dimFraction f) htu)
  by_cases hp : 0 < sectorDim t f
  · obtain ⟨s,hs,hu⟩ := upStep t u h htu
    exact (fractionUpStrict hf hs hp).le.trans (fractionDominance hf s u hu)
  · rw [dimFraction,Nat.eq_zero_of_not_pos hp,Nat.cast_zero,zero_div,dimFraction]
    positivity
termination_by weightCost (rows t)
decreasing_by exact upCost hs

theorem squareMaxDouble (hf : 0 < f) (a : Diagram (2*f) n) :
    squareMax a f = dimFraction f (doubleDiagram a) := by
  apply le_antisymm _ (doubleBound a f)
  obtain ⟨t,ht,he⟩ := squareMaxAttained a f
  rw [← he]
  apply fractionDominance hf
  intro k
  rw [doublePrefix]
  exact squareDominated a t ht k

end
end TrimmedKeyl487
