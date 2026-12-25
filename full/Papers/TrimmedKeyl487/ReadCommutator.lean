import Papers.TrimmedKeyl487.ReadCurve

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (qrTangent)

theorem readCommutator {H D : CMatrix (Fin d)} (hh : TKBounds.Herm H)
    (hd : TKBounds.Herm D) (i : Fin d) :
    (H * qrTangent D - qrTangent D * H) i i =
    (((2:ℝ) * ∑ j ∈ Finset.univ.erase i, (H i j * qrTangent D j i).re : ℝ) : ℂ) := by
  have hs (j : Fin d) : qrTangent D i j = -star (qrTangent D j i) := by
    rcases lt_trichotomy i j with hl|hl|hl
    · simp [qrTangent,hl,hl.asymm,hd j i]
    · subst j; simp [qrTangent]
    · simp [qrTangent,hl,hl.asymm,hd j i]
  have he (j : Fin d) :
      H i j * qrTangent D j i - qrTangent D i j * H j i =
        ((2 * (H i j * qrTangent D j i).re : ℝ) : ℂ) := by
    rw [hs j,hh i j,neg_mul,sub_neg_eq_add,← star_mul,Complex.star_def,Complex.add_conj]
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_sub_distrib]
  simp only [he,← Complex.ofReal_sum,← Finset.mul_sum]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp [qrTangent]

end
end TrimmedKeyl487
