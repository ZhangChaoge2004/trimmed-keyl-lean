import Papers.TrimmedKeyl487.FixedTargetCost
import Papers.TrimmedKeyl487.BellOrthogonal

open QIT QIT.TensorPower Matrix MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {I Y : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Y] {N n : ℕ} {ε δ : ℝ}
variable (E : GeneralPOVM Y (TensorPower I N)) (D : Kernel Y ℝ) [IsMarkovKernel D]

theorem bellLower (hn : 0 < n) (u : Fin n → Bool)
    (M : GeneralPOVM Y (TensorPower (BellIndex n) N))
    (K : Kernel Y ℝ) [IsMarkovKernel K]
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (ha : fixedTargetAccuracy M K (bellFamily u) ε δ) :
    Real.log (2/δ)/ε^2 ≤ 600*N := by
  have h := fixedTargetCost M K (bellOrthogonal hn u) he hs hd hu ha
  have hl : Real.log 2 ≤ Real.log (1/δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hd).mpr (by linarith))
  rw [show 2/δ = 2 * (1/δ) by ring,Real.log_mul (by norm_num) (by positivity)]
  apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
  have hh := (div_le_iff₀ (sq_pos_of_pos he)).mp h
  linarith

end
end TrimmedKeyl487
