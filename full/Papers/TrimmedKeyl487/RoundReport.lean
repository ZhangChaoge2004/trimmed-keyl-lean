import Papers.TrimmedKeyl487.RoundTraceNorm
import Papers.TrimmedKeyl487.Report

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem reportDifference (K N : ℕ) (U V : FlagUnitary d) :
    reportMatrix h K N U - reportMatrix h K N V =
      (N : ℂ)⁻¹ • (orbitOutput (shortCols h K) U - orbitOutput (shortCols h K) V) := by
  rw [reportMatrix,reportMatrix,add_sub_add_right_eq_sub,smul_sub]

theorem roundReport (K N : ℕ) (U V : FlagUnitary d) {ξ : ℝ} (hx : ‖U.val-V.val‖ ≤ ξ) :
    traceNorm (reportMatrix h K N U - reportMatrix h K N V) ≤
      2*ξ/N * donationMass (shortCols h K) := by
  have he : (N:ℂ)⁻¹ = Complex.ofReal ((N:ℝ)⁻¹) := by simp
  rw [reportDifference,he,traceNorm_real_smul_eq (by positivity)]
  apply (mul_le_mul_of_nonneg_left (roundTraceNorm (shortCols h K) U V) (by positivity)).trans
  have hm : 0 ≤ donationMass (shortCols h K) := by unfold donationMass; positivity
  rw [show 2*ξ/N * donationMass (shortCols h K) =
    (N:ℝ)⁻¹ * (donationMass (shortCols h K) * (2*ξ)) by ring]
  gcongr

end
end TrimmedKeyl487
