import Papers.TrimmedKeyl487.UpperAssembly
import Papers.TrimmedKeyl487.DensityLaw
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem keylContinuous : Continuous (keylDensity h) := by
  have hc : Continuous (TKBounds.normalizedFlagProjector h) :=
    continuous_matrix fun i j => TKBounds.flagProjectorContinuous h i j
  simp_rw [show keylDensity h = fun U =>
    (Module.finrank ℂ (TKBounds.flagCyclicSpace h) : ℂ) •
      ((modelBasis h)ᴴ * TKBounds.normalizedFlagProjector h U * modelBasis h)
      from funext (keylCompression h)]
  fun_prop

def cutLinear : CMatrix (ModelIndex (shortCols h K)) →ₗ[ℂ] CMatrix (ModelIndex h) where
  toFun := cutEffect h K
  map_add' M P := by rw [cutEffect,cutEffect,cutEffect,add_kronecker,Matrix.mul_add,Matrix.add_mul]
  map_smul' c M := by rw [cutEffect,cutEffect,smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]; rfl

theorem trimContinuous : Continuous (trimEffect h K) :=
  (cutLinear h K).continuous_of_finiteDimensional.comp (keylContinuous _)

def sectorLift (a : Diagram d n) : CMatrix (RepIndex a) →ₗ[ℂ] CMatrix (Word d n) where
  toFun M := ∑ j, jointEmbedding a j * M * (jointEmbedding a j)ᴴ
  map_add' M P := by simp only [Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c M := by simp only [Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

theorem sectorLiftOne (a : Diagram d n) : sectorLift a 1 = schurProjector a := by
  change (∑ j, jointEmbedding a j * 1 * (jointEmbedding a j)ᴴ) = _
  simp only [Matrix.mul_one]
  rfl

def fullEffect (a : Diagram d n) (U : FlagUnitary d) : CMatrix (Word d n) :=
  sectorLift a (trimEffect (heights a) (cutoff d n) U)

theorem fullEffectPositive (a : Diagram d n) (U : FlagUnitary d) : (fullEffect a U).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  exact Finset.sum_nonneg fun j _ =>
    ((trimEffectPositive (heights a) (cutoff d n) U).mul_mul_conjTranspose_same (jointEmbedding a j)).nonneg

theorem fullEffectContinuous (a : Diagram d n) : Continuous (fullEffect a) :=
  (sectorLift a).continuous_of_finiteDimensional.comp (trimContinuous _ _)

theorem sectorLiftTrace (a : Diagram d n) (M : CMatrix (RepIndex a)) (ρ : CMatrix (Fin d)) :
    (sectorLift a M * tensorPowMatrix ρ n).trace = (blockState (jointBlocks d n) a ρ * M).trace := by
  change ((∑ j, jointEmbedding a j * M * (jointEmbedding a j)ᴴ) * tensorPowMatrix ρ n).trace = _
  rw [Matrix.sum_mul,trace_sum,jointState,Matrix.smul_mul,trace_smul]
  have he (j : Fin (multiplicity a)) :
      (jointEmbedding a j * M * (jointEmbedding a j)ᴴ * tensorPowMatrix ρ n).trace =
        (repAction a ρ * M).trace := by
    rw [trace_mul_comm _ (tensorPowMatrix ρ n),← Matrix.mul_assoc,← Matrix.mul_assoc,
      jointTensor,trace_mul_cycle,← Matrix.mul_assoc,jointIso,Matrix.one_mul]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem fullBorn {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) (a : Diagram d n) (U : FlagUnitary d) :
    (fullEffect a U * tensorPowMatrix ρ n).trace.re = (diagramBlock hp a).weight (cutoff d n) U := by
  rw [fullEffect,sectorLiftTrace,diagramDensity]
  rfl

variable [NeZero d]

theorem keylMatrixIntegral :
    (∫ U, keylDensity h U ∂TKBounds.flagHaar d) = 1 := by
  have hi := (keylContinuous h).integrable_of_hasCompactSupport
    (μ:=TKBounds.flagHaar d) (HasCompactSupport.of_compactSpace _)
  ext i j
  let L : CMatrix (ModelIndex h) →ₗ[ℂ] ℂ :=
    { toFun := fun A => A i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have he := L.toContinuousLinearMap.integral_comp_comm hi
  have hx := congrArg (fun M => M i j) (keylNormalized h)
  simp only [keylMoment,Complex.ofReal_one,one_mul] at hx
  exact he.symm.trans hx

theorem trimMatrixIntegral :
    (∫ U, trimEffect h K U ∂TKBounds.flagHaar d) = 1 := by
  let L := (cutLinear h K).toContinuousLinearMap
  have hi := (keylContinuous (shortCols h K)).integrable_of_hasCompactSupport
    (μ:=TKBounds.flagHaar d) (HasCompactSupport.of_compactSpace _)
  exact (L.integral_comp_comm hi).trans ((congrArg L (keylMatrixIntegral _)).trans (cutEffectOne h K))

theorem fullIntegrable (a : Diagram d n) :
    Integrable (fullEffect a) (TKBounds.flagHaar d) :=
  (fullEffectContinuous a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem fullIntegral (a : Diagram d n) :
    (∫ U, fullEffect a U ∂TKBounds.flagHaar d) = schurProjector a := by
  let L := (sectorLift a).toContinuousLinearMap
  have hi := (trimContinuous (heights a) (cutoff d n)).integrable_of_hasCompactSupport
    (μ:=TKBounds.flagHaar d) (HasCompactSupport.of_compactSpace _)
  exact (L.integral_comp_comm hi).trans
    ((congrArg L (trimMatrixIntegral _ _)).trans (sectorLiftOne a))

end
end TrimmedKeyl487
