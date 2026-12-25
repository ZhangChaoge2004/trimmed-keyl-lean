import Papers.TrimmedKeyl487.RowSandwich

open QIT Matrix MeasureTheory
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} {P : CMatrix (Fin d)}
variable [NeZero d]

theorem rowMoment (n : ℕ) (hp : isPlane b P) :
    (∫ U, (flagShare P U)^n ∂rotations d) =
      (sectorDim (rowLabel d n) b : ℝ) / sectorDim (rowLabel d n) d := by
  have h := outerScore (rowLabel d n) (repAction (rowLabel d n) P)
    (show 1 ≤ d from Nat.pos_of_ne_zero (NeZero.ne _))
  rw [isPlaneSectorTrace _ hp,Complex.natCast_re,(rowMultiplicity d n).2,Nat.cast_one,
    one_div,inv_mul_eq_div] at h
  refine Eq.trans ?_ h
  exact integral_congr_ae (ae_of_all _ fun U => (rowSandwich n hp.1 (firstFlagPlane U)).symm)

theorem flagShareMoment (n : ℕ) (hp : isPlane b P) (h : b ≤ d) :
    (∫ U, (flagShare P U)^n ∂rotations d) =
      ∏ j ∈ Finset.range n, (((b : ℝ)+j)/((d:ℝ)+j)) :=
  (rowMoment n hp).trans (rowFraction n h)

end
end TrimmedKeyl487
