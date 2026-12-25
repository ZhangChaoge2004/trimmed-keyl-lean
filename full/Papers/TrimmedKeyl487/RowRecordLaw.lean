import Papers.TrimmedKeyl487.RowFlagLaw

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)}

theorem rowRawLaw (hn : 0 < n) (hp : ρ.PosSemidef) (hr : ρ.rank ≤ 1) :
    rawLaw hp n = (rowFlagLaw n ρ).map (Prod.mk (rowLabel d n)) := by
  rw [rawLaw,TKBounds.cartanJointLaw,Finset.sum_eq_single (rowLabel d n)]
  · rw [rowFlagMeasure hn hp]
  · intro a _ ha
    rw [otherFlagMeasure hp hr ha,Measure.map_zero]
  · simp

theorem rowRecordLaw (hn : 0 < n) (hp : ρ.PosSemidef) (hr : ρ.rank ≤ 1) :
    recordLaw hp n = (rowFlagLaw n ρ).map (Prod.mk (rowLabel d n)) := by
  rw [recordLaw,rowRawLaw hn hp hr,Measure.map_map fixMeasurable
    (measurableEmbedding_prodMk_left _).measurable]
  exact congrArg (fun f => (rowFlagLaw n ρ).map f) (keepRecord hn)

theorem rowRecordEvent (hn : 0 < n) (hp : ρ.PosSemidef) (hr : ρ.rank ≤ 1)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    ENNReal.ofReal (((trimmedPOVM d n).effect S * tensorPowMatrix ρ n).trace.re) =
      ∫⁻ U in Prod.mk (rowLabel d n) ⁻¹' S,
        ENNReal.ofReal ((sectorDim (rowLabel d n) d : ℝ) * (flagShare ρ U)^n) ∂rotations d := by
  have hm := (measurableEmbedding_prodMk_left (β:=Rotation d) (rowLabel d n)).measurable
  rw [← protocolBorn hp hs,rowRecordLaw hn hp hr,Measure.map_apply hm hs,rowFlagLaw,
    withDensity_apply _ (hm hs)]

end
end TrimmedKeyl487
