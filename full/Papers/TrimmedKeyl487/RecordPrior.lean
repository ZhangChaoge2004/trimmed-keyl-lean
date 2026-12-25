import Papers.TrimmedKeyl487.JointSlice
import Mathlib.MeasureTheory.Integral.Prod

open QIT QIT.TensorPower Matrix MeasureTheory
open scoped Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm rotationCompact

variable {Y : Type} [MeasurableSpace Y] {d n b r : ℕ}
  (M : GeneralPOVM Y (Word d n)) (a : Diagram d n)

def marginalAt (r : ℕ) (y : Y) : ℝ := marginalDensity a (schurDensity M a y) r

theorem marginalAtNonneg (r : ℕ) (y : Y) : 0 ≤ marginalAt M a r y :=
  marginalNonneg a _ (densityPositive M a y) r

theorem marginalAtMeasurable (r : ℕ) : Measurable (marginalAt M a r) :=
  measurable_const.mul ((realTrace (RepIndex a)).continuous_of_finiteDimensional.measurable.comp
    (densityMeasurable M a))

theorem marginalAtIntegrable (r : ℕ) : Integrable (marginalAt M a r) (traceMeasure M) :=
  ((realTrace (RepIndex a)).toContinuousLinearMap.integrable_comp
    (densityIntegral M a).1).const_mul _

def labelPrior (r : ℕ) : Measure Y :=
  (traceMeasure M).withDensity fun y => ENNReal.ofReal (marginalAt M a r y)

def recordPrior (r : ℕ) : Measure (Record d n Y) :=
  ∑ a, (labelPrior M a r).map (Prod.mk a)

theorem recordPriorEvent (r : ℕ) {S : Set (Record d n Y)} (hs : MeasurableSet S) :
    recordPrior M r S = ENNReal.ofReal
      (∑ a, ∫ y in labelSlice a S, marginalAt M a r y ∂traceMeasure M) := by
  rw [recordPrior,Measure.finsetSum_apply,
    ENNReal.ofReal_sum_of_nonneg (fun a _ => integral_nonneg (marginalAtNonneg M a r))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Measure.map_apply (measurableEmbedding_prodMk_left u).measurable hs,labelPrior,
    show Prod.mk u ⁻¹' S = labelSlice u S from rfl,withDensity_apply _ (sliceMeasurable u hs)]
  exact (ofReal_integral_eq_lintegral_ofReal (marginalAtIntegrable M u r).integrableOn
    (Filter.Eventually.of_forall (marginalAtNonneg M u r))).symm

def posteriorDensity (h : b ≤ d) (r : ℕ) (z : Record d n Y) (U : Rotation d) :=
  framePosterior z.1 (schurDensity M z.1 z.2) h r U

def posteriorMass [NeZero d] (h : b ≤ d) (r : ℕ) (A : Set (Rotation d)) (z : Record d n Y) :=
  ∫ U in A, posteriorDensity M h r z U ∂rotations d

variable [NeZero d] [NeZero b] (h : b ≤ d) (k : r ≤ b)

include h k in
theorem marginalProbability (hr : 0 < r) : IsProbabilityMeasure (recordPrior M r) := by
  constructor
  rw [recordPriorEvent M r MeasurableSet.univ]
  have hp := jointPosterior h k M Set.univ (MeasurableSet.univ (α:=Record d n Y))
  have he (U : Rotation d) (W : Rotation b) :
      experimentBorn M Set.univ h k U W = 1 := by
    rw [experimentBorn,GeneralPOVM.total,Matrix.one_mul,traceCopies,
      planeTrace (nestedIso (randomFrameIso h U) (randomFrameIso k W)) hr,one_pow,Complex.one_re]
  simp only [he,setIntegral_univ,posteriorIntegral _ _ h k,mul_one] at hp
  have h1 : (∑ a, ∫ y in labelSlice a Set.univ, marginalAt M a r y ∂traceMeasure M) = 1 :=
    hp.symm.trans (by simp)
  rw [h1,ENNReal.ofReal_one]

omit [NeZero d] [NeZero b] in
theorem recordPriorIntegral (r : ℕ) (g : Record d n Y → ℝ)
    (hg : ∀ u : Diagram d n, Integrable (fun y => marginalAt M u r y * g (u,y)) (traceMeasure M)) :
    Integrable g (recordPrior M r) ∧ (∫ z, g z ∂recordPrior M r) =
      ∑ u : Diagram d n, ∫ y, marginalAt M u r y * g (u,y) ∂traceMeasure M := by
  have hm (u : Diagram d n) : Measurable (fun y => ENNReal.ofReal (marginalAt M u r y)) :=
    (marginalAtMeasurable M u r).ennreal_ofReal
  have hi (u : Diagram d n) : Integrable g ((labelPrior M u r).map (Prod.mk u)) := by
    rw [(measurableEmbedding_prodMk_left u).integrable_map_iff]
    apply (integrable_withDensity_iff_integrable_smul' (hm u)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr
    simpa only [ENNReal.toReal_ofReal (marginalAtNonneg M u r _),smul_eq_mul,
      Function.comp_apply] using hg u
  refine ⟨integrable_finsetSum_measure.mpr (fun u _ => hi u),?_⟩
  rw [recordPrior,integral_finsetSum_measure (fun u _ => hi u)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(measurableEmbedding_prodMk_left u).integral_map,labelPrior,
    integral_withDensity_eq_integral_toReal_smul (hm u)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (marginalAtNonneg M u r _),smul_eq_mul]

end
end TrimmedKeyl487
