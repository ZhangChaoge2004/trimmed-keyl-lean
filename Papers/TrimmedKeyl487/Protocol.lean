import Papers.TrimmedKeyl487.FullEffect
import Papers.TrimmedKeyl487.Success

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ} [NeZero d]

def sectorRecord (a : Diagram d n) (U : FlagUnitary d) : Outcome d n := fixEmpty (a,U)

omit [NeZero d] in
theorem sectorRecordMeasurable (a : Diagram d n) : Measurable (sectorRecord a) :=
  fixMeasurable.comp (measurableEmbedding_prodMk_left a).measurable

def protocolVector (d n : ℕ) [NeZero d] :
    VectorMeasure (Outcome d n) (CMatrix (Word d n)) :=
  ∑ a : Diagram d n, ((TKBounds.flagHaar d).withDensityᵥ (fullEffect a)).map (sectorRecord a)

theorem protocolEvent {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    protocolVector d n S = ∑ a : Diagram d n,
      ∫ U in sectorRecord a ⁻¹' S, fullEffect a U ∂TKBounds.flagHaar d := by
  let L : VectorMeasure (Outcome d n) (CMatrix (Word d n)) →+ CMatrix (Word d n) :=
    { toFun := fun v => v S
      map_zero' := rfl
      map_add' := by intros; rfl }
  change L (protocolVector d n) = _
  rw [protocolVector,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hm := sectorRecordMeasurable a
  exact (VectorMeasure.map_apply _ hm hs).trans (withDensityᵥ_apply (fullIntegrable a) (hm hs))

def trimmedPOVM (d n : ℕ) [NeZero d] : GeneralPOVM (Outcome d n) (Word d n) where
  effect := protocolVector d n
  positive S hs := by
    rw [protocolEvent hs]
    apply Matrix.posSemidef_sum
    intro a _
    exact Matrix.nonneg_iff_posSemidef.mp (integral_nonneg fun U => (fullEffectPositive a U).nonneg)
  total := by
    rw [protocolEvent MeasurableSet.univ,← labelsComplete (jointBlocks d n)]
    apply Finset.sum_congr rfl
    intro a _
    rw [Set.preimage_univ,Measure.restrict_univ,fullIntegral]

def realBorn (B : CMatrix (Word d n)) : CMatrix (Word d n) →ₗ[ℝ] ℝ where
  toFun X := (X * B).trace.re
  map_add' X Y := by rw [Matrix.add_mul,trace_add,Complex.add_re]
  map_smul' c X := by simp [trace_smul,Complex.real_smul]

theorem protocolTrace {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    ((protocolVector d n S) * tensorPowMatrix ρ n).trace.re =
      ∑ a : Diagram d n, ∫ U in sectorRecord a ⁻¹' S,
        (diagramBlock hp a).weight (cutoff d n) U ∂TKBounds.flagHaar d := by
  rw [protocolEvent hs,Matrix.sum_mul,trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let L := (realBorn (tensorPowMatrix ρ n)).toContinuousLinearMap
  simp_rw [← fullBorn hp]
  exact (L.integral_comp_comm (show IntegrableOn (fullEffect a) (sectorRecord a ⁻¹' S)
    (TKBounds.flagHaar d) from (fullIntegrable a).integrableOn)).symm

theorem protocolBorn {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    recordLaw hp n S = ENNReal.ofReal (((trimmedPOVM d n).effect S * tensorPowMatrix ρ n).trace.re) := by
  change _ = ENNReal.ofReal (((protocolVector d n S) * tensorPowMatrix ρ n).trace.re)
  rw [protocolTrace hp hs,recordLaw,Measure.map_apply fixMeasurable hs,rawLaw,
    TKBounds.cartanJointLaw,Measure.finsetSum_apply]
  have hpw (a : Diagram d n) (U : FlagUnitary d) : 0 ≤ (diagramBlock hp a).weight (cutoff d n) U :=
    TKBounds.cartanDensityNonneg _ _ _ (diagramBlock hp a).positive U
  rw [ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (hpw a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Measure.map_apply (measurableEmbedding_prodMk_left a).measurable (fixMeasurable hs),
    show Prod.mk a ⁻¹' (fixEmpty ⁻¹' S) = sectorRecord a ⁻¹' S from rfl,
    TKBounds.CartanBlock.flagMeasure,withDensity_apply _ ((sectorRecordMeasurable a) hs)]
  have hi := (TKBounds.cartanWeightContinuous (diagramBlock hp a) (cutoff d n)).integrable_of_hasCompactSupport
    (μ:=TKBounds.flagHaar d) (HasCompactSupport.of_compactSpace _)
  exact (ofReal_integral_eq_lintegral_ofReal hi.integrableOn (Filter.Eventually.of_forall (hpw a))).symm

theorem protocolBornReal {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef)
    {S : Set (Outcome d n)} (hs : MeasurableSet S) :
    (recordLaw hp n).real S = ((trimmedPOVM d n).effect S * tensorPowMatrix ρ n).trace.re := by
  rw [measureReal_def,protocolBorn hp hs,ENNReal.toReal_ofReal]
  exact (Complex.nonneg_iff.mp (positivePair ((trimmedPOVM d n).positive S hs)
    (tensorPowMatrix_posSemidef hp n))).1

end
end TrimmedKeyl487
