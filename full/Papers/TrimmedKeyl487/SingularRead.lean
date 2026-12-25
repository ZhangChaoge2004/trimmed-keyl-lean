import Papers.TrimmedKeyl487.SpectralHead
import Papers.TrimmedKeyl487.GramMoments

open QIT Matrix MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def blockRoot (W : CMatrix (Fin f)) := psdSqrt (Wᴴ * W)

def singularAt (W : CMatrix (Fin f)) (i : Fin f) := spectralEntry (blockRoot W) i

local instance rootCStar : CStarAlgebra (Matrix (Fin f) (Fin f) ℂ) where

theorem blockRootContinuous : Continuous (blockRoot (f := f)) := by
  have hh : Continuous (fun W : CMatrix (Fin f) => Wᴴ * W) :=
    continuous_id.matrix_conjTranspose.matrix_mul continuous_id
  exact (CFC.continuousOn_sqrt (A := CMatrix (Fin f))).comp_continuous hh
    fun W => nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self W)

theorem singularContinuous (i : Fin f) : Continuous (fun W => singularAt W i) :=
  (spectralEntryContinuous i).comp blockRootContinuous

theorem singularNonnegative (W : CMatrix (Fin f)) (i : Fin f) : 0 ≤ singularAt W i :=
  (spectralDecompose (psdSqrt_pos _)).1 i

theorem singularTrace (W : CMatrix (Fin f)) : (∑ i, singularAt W i) = traceNorm W := by
  have he := (spectralDecompose (psdSqrt_pos (Wᴴ*W))).2 1
  simp only [pow_one] at he
  exact he.symm

theorem blockRootSq (W : CMatrix (Fin f)) : blockRoot W ^ 2 = Wᴴ * W := by
  rw [sq,blockRoot,psdSqrt_mul_self_of_posSemidef (posSemidef_conjTranspose_mul_self W)]

theorem singularSecond (W : CMatrix (Fin f)) :
    (∑ i, singularAt W i ^ 2) = gramSecond W := by
  change (∑ i, spectralEntry (blockRoot W) i ^ 2) = _
  have hp : (blockRoot W).PosSemidef := psdSqrt_pos _
  rw [← (spectralDecompose hp).2,blockRootSq,trace_mul_comm,gramSecond]

theorem singularFourth (W : CMatrix (Fin f)) :
    (∑ i, singularAt W i ^ 4) = gramFourth W := by
  change (∑ i, spectralEntry (blockRoot W) i ^ 4) = _
  have hp : (blockRoot W).PosSemidef := psdSqrt_pos _
  rw [← (spectralDecompose hp).2,show 4 = 2*2 from rfl,pow_mul,blockRootSq,gramFourth,sq,sq]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Wᴴ,Matrix.mul_assoc,Matrix.mul_assoc]

end
end TrimmedKeyl487
