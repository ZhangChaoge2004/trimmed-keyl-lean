import Papers.TrimmedKeyl487.MomentLaw
import Papers.TrimmedKeyl487.BetaMoment
import Papers.TrimmedKeyl487.RowMoment

open MeasureTheory ProbabilityTheory QIT Matrix Set
namespace TrimmedKeyl487
noncomputable section
variable {d b c : ℕ} [NeZero d] {P : CMatrix (Fin d)}

theorem shareBeta (hp : isPlane b P) (hb : 0 < b) (hc : 0 < c) (hd : b+c=d) :
    (rotations d).map (flagShare P) = betaMeasure b c := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hc' : 0 < (c:ℝ) := by exact_mod_cast hc
  have := isProbabilityMeasureBeta hb' hc'
  have hl : b ≤ d := by omega
  have ht : (b:ℝ)+c = d := by exact_mod_cast hd
  have he (n : ℕ) : (∫ U, (flagShare P U)^n ∂rotations d) =
      ∫ x, (id x)^n ∂betaMeasure b c := by
    simp only [id_eq,flagShareMoment n hp hl,betaMoment hb' hc',ht]
  have h := boundedMomentLaw (shareContinuous P).measurable measurable_id
    (ae_of_all _ (shareRange hp)) ((betaInterior b c).mono fun _ hx => Ioo_subset_Icc_self hx) he
  rwa [Measure.map_id] at h

end
end TrimmedKeyl487
