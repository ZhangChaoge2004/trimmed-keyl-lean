import Papers.TrimmedKeyl487.FlowCompression

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

variable [NeZero d]

theorem flowSectorDerivative (A : CMatrix (Fin d)) (t : ℝ) :
    HasDerivAt (TKBounds.sectorMGF h A) (TKBounds.sectorMGFDerivative h A t) t := by
  let ι := FlagIndices h
  let e : (ι → ι → ℂ) →L[ℝ] CMatrix ι :=
    LinearMap.toContinuousLinearMap
      { toFun := Matrix.of
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hd : HasDerivAt (fun s i j => TKBounds.sectorMGF h A s i j)
      (fun i j => TKBounds.sectorMGFDerivative h A t i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
      TKBounds.sectorMGFEntryDerivative h A t i j
  exact e.hasFDerivAt.comp_hasDerivAt t hd

theorem flowDerivative (A : CMatrix (Fin d)) (t : ℝ) :
    HasDerivAt (flowL h A) (flowSlope h A t) t := by
  let e : CMatrix (FlagIndices h) →L[ℝ] CMatrix (ModelIndex h) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X => (modelBasis h)ᴴ * X * modelBasis h
        map_add' := by intro X Y; rw [Matrix.mul_add,Matrix.add_mul]
        map_smul' := by intro r X; rw [Matrix.mul_smul,Matrix.smul_mul]; rfl }
  rw [show flowL h A = fun s => (modelBasis h)ᴴ * TKBounds.sectorMGF h A s * modelBasis h
      from funext (flowLCompression h A),flowSlopeCompression]
  exact e.hasFDerivAt.comp_hasDerivAt t (flowSectorDerivative h A t)

end
end TrimmedKeyl487
