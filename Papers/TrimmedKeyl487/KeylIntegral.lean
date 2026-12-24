import Papers.TrimmedKeyl487.ModelGenerator
import Papers.TrimmedKeyl487.Compression

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

local instance keylMeas {m : ℕ} : MeasurableSpace (FlagUnitary m) := borel _
local instance keylBorel {m : ℕ} : BorelSpace (FlagUnitary m) := ⟨rfl⟩
local instance keylCompact {m : ℕ} [NeZero m] : CompactSpace (FlagUnitary m) :=
  TKBounds.flagUnitaryCompact m
local instance keylProb {m : ℕ} [NeZero m] : IsProbabilityMeasure (TKBounds.flagHaar m) :=
  TKBounds.flagHaarProbability m

def keylDensity (U : FlagUnitary d) : CMatrix (ModelIndex h) :=
  (Fintype.card (ModelIndex h) : ℂ) • vecMulVec (unitFlag h U) (star (unitFlag h U))

theorem keylPositive (U : FlagUnitary d) : (keylDensity h U).PosSemidef :=
  (Matrix.posSemidef_vecMulVec_self_star _).smul (Nat.cast_nonneg _)

theorem keylCompression (U : FlagUnitary d) :
    keylDensity h U =
      (Module.finrank ℂ (TKBounds.flagCyclicSpace h) : ℂ) •
        ((modelBasis h)ᴴ * TKBounds.normalizedFlagProjector h U * modelBasis h) := by
  rw [keylDensity,cyclicDimension,TKBounds.projectorAsOuter,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul]
  have he : (star (TKBounds.flagAmplitude h U)) ᵥ* modelBasis h = star (modelFlag h U.val) := by
    rw [modelFlag,star_mulVec,conjTranspose_conjTranspose]
    rfl
  rw [he]
  congr 1
  change vecMulVec (unitFlag h U) (star (unitFlag h U)) =
    (flagNormFactor h : ℂ)⁻¹ • vecMulVec (modelFlag h U.val) (star (modelFlag h U.val))
  rw [← unitScaleSquare]
  ext i j
  simp only [unitFlag,star_smul,vecMulVec_apply,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul]
  ring

variable [NeZero d]

def keylMoment (g : FlagUnitary d → ℝ) : CMatrix (ModelIndex h) :=
  fun i j => ∫ U, (g U : ℂ) * keylDensity h U i j ∂TKBounds.flagHaar d

theorem keylIntegral (g : FlagUnitary d → ℝ) (hg : Continuous g) :
    keylMoment h g = (modelBasis h)ᴴ * TKBounds.sectorMoment h g * modelBasis h := by
  ext i j
  let D : ℂ := Module.finrank ℂ (TKBounds.flagCyclicSpace h)
  let f (a b : FlagIndices h) (U : FlagUnitary d) :=
    ((modelBasis h)ᴴ i a * D * modelBasis h b j) *
    ((g U : ℂ) * TKBounds.normalizedFlagProjector h U a b)
  have hc (a b) : Continuous (f a b) :=
    continuous_const.mul ((Complex.continuous_ofReal.comp hg).mul
      (TKBounds.flagProjectorContinuous h a b))
  have he (U : FlagUnitary d) : (g U : ℂ) * keylDensity h U i j = ∑ a, ∑ b, f a b U := by
    rw [keylCompression,Matrix.smul_apply,smul_eq_mul,Matrix.mul_assoc]
    simp only [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    dsimp only [f,D]
    ring
  change (∫ U, (g U : ℂ) * keylDensity h U i j ∂TKBounds.flagHaar d) = _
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
  dsimp only [f,D,TKBounds.sectorMoment]
  rw [integral_const_mul]
  ring

theorem keylNormalized : keylMoment h (fun _ => 1) = 1 := by
  rw [keylIntegral h _ continuous_const]
  have he : TKBounds.sectorMoment h (fun _ => 1) =
      (Module.finrank ℂ (TKBounds.flagCyclicSpace h) : ℂ) • TKBounds.cyclicFlagFrame h := by
    ext i j
    simp [TKBounds.sectorMoment,TKBounds.cyclicFlagFrame]
  have ht : TKBounds.sectorMoment h (fun _ => 1) * modelBasis h = modelBasis h := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,mulVec_single_one,he,smul_mulVec]
    apply TKBounds.cyclicHaarResolution
    rw [cyclicIsModel]
    exact basisCol _ _
  rw [Matrix.mul_assoc,ht]
  exact basisIso _

end
end TrimmedKeyl487
