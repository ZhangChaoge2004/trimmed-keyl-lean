import Papers.TrimmedKeyl487.FixedGaussian

open MeasureTheory
namespace TrimmedKeyl487

theorem testInformation {Z : Type*} [MeasurableSpace Z] {a n f R : ℕ} {ε δ : ℝ}
    (T : GaussianTest Z a n f R ε δ) (ha : 1 ≤ a) (hd : 0 < δ) (hu : δ ≤ 1/3) :
    Real.log (2*a/δ)/128 ≤ 2*(256*ε)^2/f*((n:ℝ)*R+n*((n:ℝ)-1)/R) := by
  have h := integral_mono_ae T.ent_int (T.second_int.const_mul ((256*ε)^2)) T.ou
  rw [integral_const_mul] at h
  calc
    _ ≤ _ := plantedBinaryCost ha hd hu T.planted T.p_le_one T.null_pos T.null_small
    _ ≤ _ := T.processing
    _ ≤ _ := T.chain
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left T.schur (sq_nonneg _)
    _ = _ := by ring

end TrimmedKeyl487
