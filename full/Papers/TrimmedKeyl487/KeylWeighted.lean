import Papers.TrimmedKeyl487.GroupFlow

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

local instance {s : ℕ} : MeasurableSpace (FlagUnitary s) := borel _
local instance {s : ℕ} : BorelSpace (FlagUnitary s) := ⟨rfl⟩
local instance {s : ℕ} [NeZero s] : CompactSpace (FlagUnitary s) := TKBounds.flagUnitaryCompact s
local instance {s : ℕ} [NeZero s] : IsProbabilityMeasure (TKBounds.flagHaar s) :=
  TKBounds.flagHaarProbability s
variable [NeZero d]

def keylWeighted (g : FlagUnitary d → ℂ) : CMatrix (ModelIndex h) :=
  fun i j => ∫ U, g U * keylDensity h U i j ∂TKBounds.flagHaar d

theorem keylWeightedIntegral (g : FlagUnitary d → ℂ) (hg : Continuous g) :
    keylWeighted h g = (modelBasis h)ᴴ * flagMoment h g * modelBasis h := by
  ext i j
  let D : ℂ := Module.finrank ℂ (TKBounds.flagCyclicSpace h)
  let f (a b : FlagIndices h) (U : FlagUnitary d) :=
    ((modelBasis h)ᴴ i a * D * modelBasis h b j) *
    (g U * TKBounds.normalizedFlagProjector h U a b)
  have hc (a b) : Continuous (f a b) :=
    continuous_const.mul (hg.mul
      (TKBounds.flagProjectorContinuous h a b))
  have he (U : FlagUnitary d) : g U * keylDensity h U i j = ∑ a, ∑ b, f a b U := by
    rw [keylCompression,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f,D]
    ring
  change (∫ U, g U * keylDensity h U i j ∂TKBounds.flagHaar d) = _
  simp_rw [he]
  rw [integral_finsetSum _ (fun a _ => (continuous_finsetSum _ fun b _ =>
    hc a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [integral_finsetSum _ (fun b _ => (hc a b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro b _
  dsimp only [f,D,flagMoment]
  rw [integral_const_mul]
  ring

theorem realWeighted (g : FlagUnitary d → ℝ) :
    keylWeighted h (fun U => (g U : ℂ)) = keylMoment h g := rfl

end
end TrimmedKeyl487
