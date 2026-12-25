import Papers.TrimmedKeyl487.Density
import Papers.TrimmedKeyl487.Representation
import Mathlib.Analysis.Matrix.MeasurableSpace

open QIT Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

/-- 不限制结果空间。归一及逐事件正性以外的可数可加性由向量测度提供。 -/
structure GeneralPOVM (Y ι : Type) [MeasurableSpace Y] [Fintype ι] [DecidableEq ι] where
  effect : VectorMeasure Y (CMatrix ι)
  positive : ∀ s, MeasurableSet s → (effect s).PosSemidef
  total : effect univ = 1

variable {Y ι : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]

local instance matrixContinuousENorm : ContinuousENorm (CMatrix ι) :=
  SeminormedAddGroup.toContinuousENorm

def realTrace (ι : Type) [Fintype ι] : CMatrix ι →ₗ[ℝ] ℝ where
  toFun X := X.trace.re
  map_add' X Y := by rw [trace_add,Complex.add_re]
  map_smul' c X := by simp [trace_smul,Complex.real_smul]

def signedTrace (M : GeneralPOVM Y ι) : SignedMeasure Y :=
  M.effect.mapRange (realTrace ι).toAddMonoidHom (realTrace ι).continuous_of_finiteDimensional

theorem signedTracePositive (M : GeneralPOVM Y ι) : 0 ≤[univ] signedTrace M := by
  rw [VectorMeasure.restrict_univ,VectorMeasure.restrict_univ]
  intro s hs
  exact (Complex.nonneg_iff.mp (M.positive s hs).trace_nonneg).1

def traceMeasure (M : GeneralPOVM Y ι) : Measure Y :=
  (signedTrace M).toMeasureOfZeroLE univ MeasurableSet.univ (signedTracePositive M)

instance (M : GeneralPOVM Y ι) : IsFiniteMeasure (traceMeasure M) := by
  unfold traceMeasure
  infer_instance

theorem traceMeasureReal (M : GeneralPOVM Y ι) (s : Set Y) (hs : MeasurableSet s) :
    (traceMeasure M).real s = (M.effect s).trace.re := by
  rw [traceMeasure,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hs,univ_inter]
  rfl

theorem traceMeasureEntry (M : GeneralPOVM Y ι) (s : Set Y) (hs : MeasurableSet s) :
    ((traceMeasure M).real s : ℂ) = (M.effect s).trace := by
  rw [traceMeasureReal M s hs]
  apply Complex.conj_eq_iff_re.mp
  change star _ = _
  rw [← trace_conjTranspose,(M.positive s hs).isHermitian.eq]

theorem traceMeasureTotal (M : GeneralPOVM Y ι) :
    (traceMeasure M).real univ = Fintype.card ι := by
  rw [traceMeasureReal M univ MeasurableSet.univ,M.total,trace_one,Complex.natCast_re]

theorem traceAbsolute (M : GeneralPOVM Y ι) :
    M.effect ≪ᵥ (traceMeasure M).toENNRealVectorMeasure := by
  apply VectorMeasure.AbsolutelyContinuous.mk
  intro s hs he
  rw [Measure.toENNRealVectorMeasure_apply_measurable hs] at he
  apply (M.positive s hs).trace_eq_zero_iff.mp
  rw [← traceMeasureEntry M s hs,measureReal_def,he]
  simp

def traceSlice (ι : Type) [Fintype ι] : Set (CMatrix ι) :=
  {D | D.PosSemidef ∧ D.trace = 1}

theorem traceSliceClosed (ι : Type) [Fintype ι] : IsClosed (traceSlice ι) := by
  exact Matrix.posSemidef_is_closed.inter (isClosed_eq (by fun_prop) continuous_const)

theorem averageInSlice (M : GeneralPOVM Y ι) {D : Y → CMatrix ι} {s : Set Y}
    (hs : MeasurableSet s) (hn : traceMeasure M s ≠ 0)
    (he : (∫ y in s, D y ∂traceMeasure M) = M.effect s) :
    (⨍ y in s, D y ∂traceMeasure M) ∈ traceSlice ι := by
  rw [setAverage_eq,he]
  have hp : 0 < (traceMeasure M).real s := lt_of_le_of_ne measureReal_nonneg
    ((measureReal_ne_zero_iff (measure_ne_top _ _)).mpr hn).symm
  constructor
  · exact (M.positive s hs).smul (inv_nonneg.mpr hp.le)
  · rw [trace_smul,← traceMeasureEntry M s hs,Complex.real_smul,Complex.ofReal_inv,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hp.ne')]

theorem hasTraceDensity (M : GeneralPOVM Y ι) :
    ∃ D : Y → CMatrix ι, Measurable D ∧ Integrable D (traceMeasure M) ∧
      (∀ y, (D y).PosSemidef) ∧ (∀ᵐ y ∂traceMeasure M, (D y).trace = 1) ∧
      ∀ s : Set Y, MeasurableSet s → (∫ y in s, D y ∂traceMeasure M) = M.effect s := by
  have hb : BorelSpace (CMatrix ι) := inferInstance
  obtain ⟨f,hm,hi,he⟩ := @vectorDensity Y (CMatrix ι) _ _ _ _ _ hb M.effect _ _ (traceAbsolute M)
  have hc := @closedOfAverages Y (CMatrix ι) _ _ _ _ _ hb _ _ _ _ hm hi (traceSliceClosed ι)
    (fun s hs hn => averageInSlice M hs hn (he s hs))
  let A := f ⁻¹' traceSlice ι
  have ha : MeasurableSet A := hm (traceSliceClosed ι).measurableSet
  have hd : A.indicator f =ᵐ[traceMeasure M] f :=
    hc.mono fun y h => indicator_of_mem (show y ∈ A from h) f
  refine ⟨A.indicator f,hm.indicator ha,hi.indicator ha,?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ A
    · rw [indicator_of_mem hy]
      exact (show f y ∈ traceSlice ι from hy).1
    · rw [indicator_of_notMem hy]
      exact Matrix.PosSemidef.zero
  · filter_upwards [hc,hd] with y hy hh
    rw [hh]
    exact hy.2
  · intro s hs
    exact (integral_congr_ae (ae_restrict_of_ae hd)).trans (he s hs)

end
end TrimmedKeyl487
