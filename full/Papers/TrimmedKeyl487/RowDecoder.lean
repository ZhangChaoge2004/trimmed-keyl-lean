import Papers.TrimmedKeyl487.RowDonation

open QIT Matrix MeasureTheory
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

theorem rowDecoderDiagonal (hd : 1 < d) (hn : 0 < n) (U : FlagUnitary d) (i : Fin d)
    (hi : i.val + 1 = d) :
    ((U.valᴴ * decoder (rowLabel d n,U) * U.val) i i).re = -(n:ℝ)⁻¹ := by
  have hu : U.valᴴ * U.val = 1 := (Unitary.mem_iff.mp U.property).1
  have hk := (cutoffBounds (Nat.pos_of_ne_zero (NeZero.ne d)) hn).1
  change ((U.valᴴ * reportMatrix (heights (rowLabel d n)) (cutoff d n) n U * U.val) i i).re = _
  rw [reportMatrix,(rowCut _ hk).2,Nat.cast_zero,zero_div,zero_smul,add_zero,
    orbitOutput,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hu,Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one,Matrix.smul_apply,
    diagonal_apply_eq,smul_eq_mul]
  have he := rowLastDonation hd hn i hi
  unfold donationReal at he
  simp [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,he]

theorem rowDecoderNotPositive (hd : 1 < d) (hn : 0 < n) (U : FlagUnitary d) :
    ¬ (decoder (rowLabel d n,U)).PosSemidef := by
  let i : Fin d := ⟨d-1,by omega⟩
  intro hp
  have he := (Complex.nonneg_iff.mp ((hp.conjTranspose_mul_mul_same U.val).diag_nonneg (i:=i))).1
  rw [rowDecoderDiagonal hd hn U i (by dsimp [i]; omega)] at he
  exact (neg_lt_zero.mpr (by positivity : (0:ℝ) < (n:ℝ)⁻¹)).not_ge he

end
end TrimmedKeyl487
