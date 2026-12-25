import Papers.TrimmedKeyl487.OrderedSpectrum

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {m f : ℕ}

def headScore (f : ℕ) (v : Fin m → ℝ) : ℝ := ∑ i, firstRows f i * v i

theorem headScoreSum (h : f ≤ m) (v : Fin m → ℝ) :
    headScore f v = ∑ i : Fin f, v (Fin.castLE h i) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h) _ _ ?_ ?_
  · intro i hi
    have he : ¬i.val < f := fun hl => hi ⟨⟨i.val,hl⟩,rfl⟩
    simp [firstRows,he]
  · intro i
    simp [firstRows]

theorem headGap (h : f < m) (v p : Fin m → ℝ) (hp : ∑ i, p i = f) :
    headScore f v - ∑ i, p i * v i =
      ∑ i, (firstRows f i - p i) * (v i - v ⟨f,h⟩) := by
  simp only [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,Finset.sum_sub_distrib,firstRowsSum h.le,hp,sub_self,zero_mul,sub_zero]
  simp only [sub_mul,Finset.sum_sub_distrib,headScore]

theorem headGapTerm (h : f < m) {v p : Fin m → ℝ} (hv : Antitone v)
    (hb : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (i : Fin m) :
    0 ≤ (firstRows f i - p i) * (v i - v ⟨f,h⟩) := by
  by_cases hi : i.val < f
  · rw [firstRows,ite_eq_left hi]
    exact mul_nonneg (sub_nonneg.mpr (hb i).2) (sub_nonneg.mpr (hv (show i ≤ ⟨f,h⟩ from hi.le)))
  · rw [firstRows,ite_eq_right hi]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hb i).1)
      (sub_nonpos.mpr (hv (show (⟨f,h⟩ : Fin m) ≤ i from le_of_not_gt hi)))

theorem headMax (h : f < m) {v p : Fin m → ℝ} (hv : Antitone v)
    (hb : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp : ∑ i, p i = f) :
    ∑ i, p i * v i ≤ headScore f v := by
  rw [← sub_nonneg,headGap h v p hp]
  exact Finset.sum_nonneg fun i _ => headGapTerm h hv hb i

theorem headTight (h : f < m) {v p : Fin m → ℝ} (hv : StrictAnti v)
    (hb : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hp : ∑ i, p i = f)
    (he : ∑ i, p i * v i = headScore f v) :
    ∑ i, p i * firstRows f i = f := by
  have hz := headGap h v p hp
  rw [he,sub_self] at hz
  have heq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => headGapTerm h hv.antitone hb i)).mp hz.symm
  refine Eq.trans ?_ (firstRowsSum h.le)
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < f
  · have hs := sub_pos.mpr (hv (show i < ⟨f,h⟩ from hi))
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp (heq i (Finset.mem_univ _))).resolve_right hs.ne')
    rw [← hx,firstRows,ite_eq_left hi,one_mul]
  · rw [firstRows,ite_eq_right hi,mul_zero]

end
end TrimmedKeyl487
