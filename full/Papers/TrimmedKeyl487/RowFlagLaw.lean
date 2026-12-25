import Papers.TrimmedKeyl487.KeepRecord

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d] {ρ : CMatrix (Fin d)}

def rowFlagLaw (n : ℕ) (ρ : CMatrix (Fin d)) : Measure (Rotation d) :=
  (rotations d).withDensity fun U =>
    ENNReal.ofReal ((sectorDim (rowLabel d n) d : ℝ) * (flagShare ρ U)^n)

theorem rowFlagMeasure (hn : 0 < n) (hp : ρ.PosSemidef) :
    (diagramBlock hp (rowLabel d n)).flagMeasure (cutoff d n) = rowFlagLaw n ρ := by
  change (rotations d).withDensity (fun U => ENNReal.ofReal
    ((diagramBlock hp (rowLabel d n)).weight (cutoff d n) U)) = _
  apply congrArg ((rotations d).withDensity)
  funext U
  rw [← fullBorn hp,rowBorn hn hp.isHermitian]

theorem otherFlagMeasure (hp : ρ.PosSemidef) (hr : ρ.rank ≤ 1)
    {a : Diagram d n} (ha : a ≠ rowLabel d n) :
    (diagramBlock hp a).flagMeasure (cutoff d n) = 0 := by
  have he (U : Rotation d) : (diagramBlock hp a).weight (cutoff d n) U = 0 := by
    rw [← fullBorn hp,fullEffect,sectorLiftTrace,jointState,outsideRow hr ha,
      smul_zero,Matrix.zero_mul,trace_zero,Complex.zero_re]
  simp only [TKBounds.CartanBlock.flagMeasure,he,ENNReal.ofReal_zero]
  exact withDensity_zero

end
end TrimmedKeyl487
