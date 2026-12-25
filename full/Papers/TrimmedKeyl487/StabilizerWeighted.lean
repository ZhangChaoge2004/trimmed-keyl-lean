import Papers.TrimmedKeyl487.StabilizerAverage

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

theorem stabilizerWeighted {B : CMatrix (Fin d)} (hb : B.IsHermitian)
    (a : Fin d → ℂ) (U : FlagUnitary d) :
    (∫ W : rowStabilizer h, TKBounds.weightedFlagRead a B (U * W.val).val ∂stabilizerHaar h) =
    ∑ i, a i * TKBounds.classAverage (TKBounds.rowsOfColumns h)
      (fun j => TKBounds.flagConjugate B U.val j j) i := by
  let X := TKBounds.flagConjugate B U.val
  let f := fun (i : Fin d) (W : rowStabilizer h) => TKBounds.flagConjugate X W.val.val i i
  have he (W : rowStabilizer h) (i : Fin d) :
      ((TKBounds.flagConjugate B (U * W.val).val i i).re : ℂ) = f i W := by
    let V := (U * W.val).val
    have hv : (Vᴴ * B * V).IsHermitian := by
      rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
        hb.eq,Matrix.mul_assoc]
    refine (Complex.conj_eq_iff_re.mp (hv.apply i i)).trans ?_
    change (star (U.val * W.val.val) * B * (U.val * W.val.val)) i i = _
    simp only [f,X,TKBounds.flagConjugate,star_mul,Matrix.mul_assoc]
  calc
    _ = ∫ W, ∑ i, a i * f i W ∂stabilizerHaar h := by
      apply integral_congr_ae
      filter_upwards with W
      simp only [TKBounds.weightedFlagRead,he]
    _ = ∑ i, ∫ W, a i * f i W ∂stabilizerHaar h := integral_finsetSum _ fun i _ =>
      (continuous_const.mul (stabilizerContinuous h X i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    _ = _ := by simp only [integral_const_mul,f,stabilizerAverage,X]

end
end TrimmedKeyl487
