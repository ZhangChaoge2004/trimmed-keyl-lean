import Papers.TrimmedKeyl487.StabilizerWeighted

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

attribute [local instance] stabilizerMeas stabilizerCompact stabilizerBorel stabilizerProb
  stabilizerHaarMeasure stabilizerRight
variable [NeZero d]

theorem stabilizerDonation {B : CMatrix (Fin d)} (hb : B.IsHermitian) (U : FlagUnitary d) :
    (∫ W : rowStabilizer h, TKBounds.rawFlagRead h B (U * W.val).val ∂stabilizerHaar h) =
    TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val := by
  let τ := TKBounds.rowsOfColumns h
  let a := TKBounds.unaveragedCoefficient τ
  let c := TKBounds.donationCoefficient h
  let v := TKBounds.classAverage τ (fun j => TKBounds.flagConjugate B U.val j j)
  have hv (i j : Fin d) (he : τ i = τ j) : v i = v j := by
    simp [v,TKBounds.classAverage,TKBounds.flagRowClass,he]
  have hc (W : rowStabilizer h) :
      TKBounds.weightedFlagRead c B (U * W.val).val = TKBounds.weightedFlagRead c B U.val := by
    rw [← orbitOutputRead h (U*W.val) hb,← orbitOutputRead h U hb,stabilizerOutput h W.property]
  calc
    _ = ∑ i, a i * v i := stabilizerWeighted h hb a U
    _ = ∑ i, c i * v i := (TKBounds.sumClassAverage τ a v hv).symm
    _ = ∫ W : rowStabilizer h, TKBounds.weightedFlagRead c B (U * W.val).val
        ∂stabilizerHaar h := (stabilizerWeighted h hb c U).symm
    _ = _ := by simp only [hc,integral_const,probReal_univ,one_smul]; rfl

end
end TrimmedKeyl487
