import Papers.TrimmedKeyl487.RSKRecordTail

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

omit [NeZero d] in
theorem discardRealCut (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    {z : Outcome d n | a < (jCount z : ℝ)} = {z | ⌊a⌋₊+1 ≤ jCount z} := by
  ext z
  exact (Nat.floor_lt ha).symm

theorem discardRealTail (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (n : ℕ)
    {a : ℝ} (ha : 0 ≤ a) :
    let v := ⌊a⌋₊ + 1
    1 ≤ v ∧ a < (v : ℝ) ∧
      (recordLaw hp n).real {z | a < (jCount z : ℝ)} =
        (recordLaw hp n).real {z | v ≤ jCount z} ∧
      (recordLaw hp n).real {z | v ≤ jCount z} ≤ (1/8 : ℝ)^v ∧
      (1/8 : ℝ)^v ≤ Real.exp (-Real.log 8 * a) := by
  dsimp only
  have hc : a < ((⌊a⌋₊+1 : ℕ):ℝ) := by simpa using Nat.lt_floor_add_one a
  refine ⟨Nat.succ_pos _,hc,congrArg _ (discardRealCut n ha),rskRecordPower hp hρ n _,?_⟩
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hc.le
    (neg_nonpos.mpr (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8))))
  rwa [mul_comm (-Real.log 8) _,Real.exp_nat_mul,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ)<8),← one_div] at he

end
end TrimmedKeyl487
