import Papers.TrimmedKeyl487.ZeroBoxDensity

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem emptyBranch (a : Diagram d n) (hn : 0 < n)
    (hz : ∑ i, (shortCols (heights a) (cutoff d n) i).val = 0) (U : FlagUnitary d) :
    let s := shortCols (heights a) (cutoff d n)
    Fintype.card (ModelIndex s) = 1 ∧ TKBounds.donationCoefficient s = 0 ∧
    keylDensity s U = 1 ∧ fullEffect a U = schurProjector a ∧
    sectorRecord a U = (a,1) ∧ jCount (sectorRecord a U) = n ∧
    decoder (sectorRecord a U) = (d:ℂ)⁻¹ • (1:CMatrix (Fin d)) := by
  have he : sectorRecord a U = (a,1) := by
    rw [sectorRecord,fixEmpty,recordedFlag]
    simp only [hz,ite_true]
  have hj := (trimmedSize (heights a) (heightsSorted a) (cutoff d n)).symm.trans (heightsSum a)
  rw [hz,zero_add] at hj
  refine ⟨zeroBoxModel _ hz,donationEmpty _ hz,zeroBoxDensity _ hz U,zeroBoxFull a hz U,he,?_,?_⟩
  · exact hj
  · rw [he]
    exact reportEmpty _ _ _ (heightsSorted a) (heightsSum a) hn hz 1

end
end TrimmedKeyl487
