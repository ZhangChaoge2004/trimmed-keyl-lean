import Papers.TrimmedKeyl487.TrimDonation
import Papers.TrimmedKeyl487.ComplexMatNorm
import QIT.States.TraceNorm.Variational

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem opEntryBound (A : CMatrix (Fin d)) (i j : Fin d) : ‖A i j‖ ≤ ‖A‖ := by
  have hx := mulVecSq A (Pi.single j (1:ℂ))
  rw [mulVec_single_one] at hx
  have hs : ∑ l : Fin d, ‖(Pi.single j (1:ℂ) : Fin d → ℂ) l‖^2 = 1 := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [hl]
    · simp
  rw [hs,mul_one] at hx
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  exact (Finset.single_le_sum (f:=fun l => ‖A l j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans hx

theorem donationNorm (i : Fin d) : ‖TKBounds.donationCoefficient h i‖ = |donationReal h i| := by
  have he : star (TKBounds.donationCoefficient h i) = TKBounds.donationCoefficient h i :=
    congrFun (donationStar h) i
  have hr : (donationReal h i:ℂ) = TKBounds.donationCoefficient h i :=
    Complex.conj_eq_iff_re.mp he
  exact (congrArg norm hr.symm).trans (Complex.norm_real _ |>.trans (Real.norm_eq_abs _))

theorem donationTrace (A : CMatrix (Fin d)) :
    ‖(diagonal (TKBounds.donationCoefficient h) * A).trace‖ ≤ donationMass h * ‖A‖ := by
  simp only [Matrix.trace,diag_apply,diagonal_mul,donationMass,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,donationNorm]
  exact mul_le_mul_of_nonneg_left (opEntryBound A i i) (abs_nonneg _)

end
end TrimmedKeyl487
