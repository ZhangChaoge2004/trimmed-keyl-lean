import Papers.TrimmedKeyl487.Refinement
import QIT.Util.Matrix.PosSqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

attribute [local instance] matrixContinuousENorm

variable {Y ι : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι] {d n : ℕ}

theorem positivePair {A B : CMatrix ι} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have he := (hb.mul_mul_conjTranspose_same (psdSqrt A)).trace_nonneg
  rw [(psdSqrt_isHermitian A).eq,trace_mul_comm,← Matrix.mul_assoc,
    psdSqrt_mul_self_of_posSemidef ha] at he
  exact he

def traceFunctional (B : CMatrix ι) : CMatrix ι →ₗ[ℂ] ℂ where
  toFun X := (X * B).trace
  map_add' X Y := by rw [Matrix.add_mul,trace_add]
  map_smul' c X := by rw [Matrix.smul_mul,trace_smul];rfl

def effectLinear (a : Diagram d n) : CMatrix (Word d n) →ₗ[ℂ] CMatrix (RepIndex a) where
  toFun X := blockEffect (jointBlocks d n) a X
  map_add' X Y := by simp only [blockEffect,Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [blockEffect,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum,RingHom.id_apply]

def operatorDensity (M : GeneralPOVM Y ι) := (hasTraceDensity M).choose

def schurDensity (M : GeneralPOVM Y (Word d n)) (a : Diagram d n) (y : Y) :=
  blockEffect (jointBlocks d n) a (operatorDensity M y)

theorem densityMeasurable (M : GeneralPOVM Y (Word d n)) (a : Diagram d n) :
    Measurable (schurDensity M a) :=
  (effectLinear a).continuous_of_finiteDimensional.measurable.comp (hasTraceDensity M).choose_spec.1

theorem densityPositive (M : GeneralPOVM Y (Word d n)) (a : Diagram d n) (y : Y) :
    (schurDensity M a y).PosSemidef :=
  blockEffectPSD _ _ ((hasTraceDensity M).choose_spec.2.2.1 y)

theorem densityIntegral (M : GeneralPOVM Y (Word d n)) (a : Diagram d n) :
    Integrable (schurDensity M a) (traceMeasure M) ∧
    ∀ s : Set Y, MeasurableSet s → (∫ y in s, schurDensity M a y ∂traceMeasure M) =
      blockEffect (jointBlocks d n) a (M.effect s) := by
  let L := (effectLinear a).toContinuousLinearMap
  have hi : Integrable (operatorDensity M) (traceMeasure M) := (hasTraceDensity M).choose_spec.2.1
  refine ⟨L.integrable_comp hi,?_⟩
  intro s hs
  have he : (∫ y in s, operatorDensity M y ∂traceMeasure M) = M.effect s :=
    (hasTraceDensity M).choose_spec.2.2.2.2 s hs
  exact (L.integral_comp_comm (show IntegrableOn (operatorDensity M) s _ from hi.integrableOn)).trans
    (congrArg L he)

theorem densityLikelihood (M : GeneralPOVM Y (Word d n)) (a : Diagram d n)
    {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    (∀ y, 0 ≤ (schurDensity M a y * repAction a ρ).trace) ∧
    Integrable (fun y => (schurDensity M a y * repAction a ρ).trace) (traceMeasure M) :=
  ⟨fun y => positivePair (densityPositive M a y) (physicalPositive a hp),
   (traceFunctional (repAction a ρ)).toContinuousLinearMap.integrable_comp (densityIntegral M a).1⟩

theorem densityEvent (M : GeneralPOVM Y (Word d n)) {ρ : CMatrix (Fin d)} (hh : ρ.IsHermitian)
    {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    ((schurRefinement M).effect S * tensorPowMatrix ρ n).trace =
      ∑ a : Diagram d n, ∫ y in labelSlice a S,
        (schurDensity M a y * repAction a ρ).trace ∂traceMeasure M := by
  rw [refinedEvent M hh hs]
  apply Finset.sum_congr rfl
  intro a _
  let L := (traceFunctional (repAction a ρ)).toContinuousLinearMap
  have he := (densityIntegral M a).2 _ (sliceMeasurable a hs)
  exact ((L.integral_comp_comm
    (show IntegrableOn (schurDensity M a) (labelSlice a S) _ from
      (densityIntegral M a).1.integrableOn)).trans (congrArg L he)).symm

theorem repHomogeneous (a : Diagram d n) (c : ℂ) (P : CMatrix (Fin d)) :
    repAction a (c • P) = c^n • repAction a P := by
  have he : tensorPowMatrix (c • P) n = c^n • tensorPowMatrix P n := by
    ext x y
    rw [copiesEntry,Matrix.smul_apply,copiesEntry]
    simp only [Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
  rw [← directCompression,he,Matrix.mul_smul,Matrix.smul_mul,directCompression]

theorem subspaceDensityEvent (M : GeneralPOVM Y (Word d n)) (R : ℕ)
    {P : CMatrix (Fin d)} (hh : P.IsHermitian) {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    ((schurRefinement M).effect S * tensorPowMatrix ((R : ℝ)⁻¹ • P) n).trace =
      ∑ a : Diagram d n, ∫ y in labelSlice a S,
        ((R : ℂ)⁻¹)^n * (schurDensity M a y * repAction a P).trace ∂traceMeasure M := by
  rw [densityEvent M (hh.smul (show IsSelfAdjoint (R : ℝ)⁻¹ from rfl)) hs]
  have he : (R : ℝ)⁻¹ • P = (R : ℂ)⁻¹ • P := by
    ext i j
    rw [Matrix.smul_apply,Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,
      Complex.ofReal_natCast,smul_eq_mul]
  simp_rw [he,repHomogeneous,Matrix.mul_smul,trace_smul,smul_eq_mul]

theorem densityTotal (M : GeneralPOVM Y (Word d n)) {ρ : CMatrix (Fin d)}
    (hh : ρ.IsHermitian) (ht : ρ.trace = 1) :
    (∑ a : Diagram d n, ∫ y, (schurDensity M a y * repAction a ρ).trace ∂traceMeasure M) = 1 := by
  have he := densityEvent M hh (MeasurableSet.univ (α := Record d n Y))
  simp only [GeneralPOVM.total,Matrix.one_mul,traceCopies,ht,one_pow,labelSlice,
    Set.preimage_univ,setIntegral_univ] at he
  exact he.symm

end
end TrimmedKeyl487
