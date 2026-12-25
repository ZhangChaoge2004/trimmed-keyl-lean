import Papers.TrimmedKeyl487.EmptyBranch

open QIT Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

theorem emptyAtom (a : Diagram d n) (hn : 0 < n)
    (hz : ∑ i, (shortCols (heights a) (cutoff d n) i).val = 0) :
    (trimmedPOVM d n).effect {(a,1)} = schurProjector a := by
  let S : Set (Outcome d n) := {(a,1)}
  change protocolVector d n S = _
  rw [protocolEvent (show MeasurableSet S from measurableSet_singleton _),Finset.sum_eq_single a]
  · have he : sectorRecord a ⁻¹' S = univ := by
      ext U
      exact iff_of_true (show sectorRecord a U = (a,1) from
        (emptyBranch a hn hz U).2.2.2.2.1) (mem_univ _)
    rw [he,Measure.restrict_univ,fullIntegral]
  · intro b _ hb
    have he : sectorRecord b ⁻¹' S = ∅ := by
      ext U
      exact iff_of_false (fun h => hb (congrArg Prod.fst (show sectorRecord b U = (a,1) from h)))
        (notMem_empty _)
    rw [he,setIntegral_empty]
  · simp

theorem emptyAtomMass (a : Diagram d n) (hn : 0 < n)
    (hz : ∑ i, (shortCols (heights a) (cutoff d n) i).val = 0)
    {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    (recordLaw hp n).real {(a,1)} = (physicalWeight a ρ).re := by
  rw [protocolBornReal hp (measurableSet_singleton _),emptyAtom a hn hz,
    ← sectorLiftOne,sectorLiftTrace,Matrix.mul_one,jointProbability]

end
end TrimmedKeyl487
