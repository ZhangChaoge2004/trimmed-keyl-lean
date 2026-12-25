import Papers.TrimmedKeyl487.StabilizerTerm

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

open TKBounds (sectorGenerator normalizedFlagProjector flagProjectorContinuous flagCyclicSpace
  flagHaar flagJordanEntry flagOuterEntry sectorGeneratorProjector)
local instance {s : ℕ} : MeasurableSpace (FlagUnitary s) := borel _
local instance {s : ℕ} : BorelSpace (FlagUnitary s) := ⟨rfl⟩
local instance {s : ℕ} [NeZero s] : CompactSpace (FlagUnitary s) := TKBounds.flagUnitaryCompact s
local instance {s : ℕ} [NeZero s] : IsProbabilityMeasure (TKBounds.flagHaar s) :=
  TKBounds.flagHaarProbability s
variable [NeZero d]

def flagMoment (w : FlagUnitary d → ℂ) : CMatrix (FlagIndices h) :=
  fun i j => (Module.finrank ℂ (flagCyclicSpace h) : ℂ) *
    ∫ U : FlagUnitary d, w U * normalizedFlagProjector h U i j ∂flagHaar d

theorem weightedJordan (B : CMatrix (Fin d)) (hB : star B = B)
    (g : CMatrix (Fin d) → ℂ) (hc : Continuous g) (q : FlagUnitary d → ℂ)
    (he : ∀ i j : FlagIndices h,
      (∫ U : FlagUnitary d, g U.val * flagJordanEntry h B U.val i j ∂flagHaar d) =
      ∫ U : FlagUnitary d, q U * flagOuterEntry h U.val i j ∂flagHaar d) :
    sectorGenerator h B * flagMoment h (fun U => g U.val) +
      flagMoment h (fun U => g U.val) * sectorGenerator h B = flagMoment h q := by
  let T := sectorGenerator h B
  let P := normalizedFlagProjector h
  let w := fun U : FlagUnitary d => g U.val
  let μ := flagHaar d
  let D : ℂ := Module.finrank ℂ (flagCyclicSpace h)
  have hw : Continuous (fun U : FlagUnitary d => w U) :=
    hc.comp continuous_subtype_val
  have hi (i j) : Integrable (fun U : FlagUnitary d => w U * P U i j) μ :=
    (hw.mul (flagProjectorContinuous h i j)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm (i j) : flagMoment h w i j = D * ∫ U : FlagUnitary d, w U * P U i j ∂μ := rfl
  ext i j
  have hleft : (T*flagMoment h w) i j =
      D*(∫ U : FlagUnitary d, w U*(T*P U) i j ∂μ) := by
    simp only [Matrix.mul_apply,hm,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun k _ =>
      ((hi k j).const_mul (T i k)).congr (.of_forall fun z => by ring))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [show (fun U : FlagUnitary d => w U*(T i k*P U k j)) = fun U : FlagUnitary d => T i k*(w U*P U k j)
      by funext U; ring,integral_const_mul]; ring
  have hright : (flagMoment h w*T) i j =
      D*(∫ U : FlagUnitary d, w U*(P U*T) i j ∂μ) := by
    simp only [Matrix.mul_apply,hm,Finset.mul_sum]
    rw [integral_finsetSum Finset.univ (fun k _ =>
      ((hi i k).mul_const (T k j)).congr (.of_forall fun z => by ring))]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    simp only [← mul_assoc,integral_mul_const]
  have hc1 : Continuous (fun U : FlagUnitary d => w U*(T*P U) i j) := hw.mul
    (continuous_finsetSum _ fun k _ => continuous_const.mul (flagProjectorContinuous h k j))
  have hc2 : Continuous (fun U : FlagUnitary d => w U*(P U*T) i j) := hw.mul
    (continuous_finsetSum _ fun k _ => (flagProjectorContinuous h i k).mul continuous_const)
  change (T*flagMoment h w) i j + (flagMoment h w*T) i j = _
  rw [hleft,hright,← mul_add,← integral_add
    (hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hc2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply congrArg (D*·)
  calc
    _ = ∫ U : FlagUnitary d, (w U*flagJordanEntry h B U i j)/(TKBounds.flagNormFactor h:ℂ) ∂μ := by
      apply integral_congr_ae; filter_upwards with U
      rw [← mul_add,← Matrix.add_apply,sectorGeneratorProjector h B hB]; ring
    _ = _ := by
      rw [integral_div,show (∫ U, w U * flagJordanEntry h B U.val i j ∂μ) =
          ∫ U, q U * flagOuterEntry h U.val i j ∂μ from he i j,← integral_div]
      apply integral_congr_ae; filter_upwards with U
      unfold normalizedFlagProjector
      ring

end
end TrimmedKeyl487
