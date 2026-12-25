import Papers.TrimmedKeyl487.QRProjector

open QIT Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem qrOuterScale {ι : Type} (x : ι → ℂ) (a : ℂ) (ha : star a = a) :
    vecMulVec (a • x) (star (a • x)) = (a^2) • vecMulVec x (star x) := by
  ext i j
  rw [star_smul,ha,vecMulVec_apply,Matrix.smul_apply,vecMulVec_apply,Pi.smul_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  ring

theorem qrCharacterDouble (R : CMatrix (Fin d)) :
    qrCharacter h R ^ 2 = ∏ i, R i i ^ (2 * rowSize h i) := by
  rw [qrCharacter,← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun i _ => (pow_mul' _ _ _).symm)

end
end TrimmedKeyl487
