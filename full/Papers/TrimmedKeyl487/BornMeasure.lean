import Papers.TrimmedKeyl487.FrameLikelihood
import Mathlib.Probability.Kernel.Defs

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped ENNReal Matrix.Norms.Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm

variable {A Y ι : Type} [MeasurableSpace Y] [Fintype ι] [DecidableEq ι]
   (M : GeneralPOVM Y ι) {T : CMatrix ι} (hp : T.PosSemidef)

def signedBorn (T : CMatrix ι) : SignedMeasure Y :=
  M.effect.mapRange (pairRe T).toAddMonoidHom (pairRe T).continuous_of_finiteDimensional

theorem signedBornReal (T : CMatrix ι) (S : Set Y) :
    signedBorn M T S = (M.effect S * T).trace.re := by
  rw [trace_mul_comm]
  rfl

include hp in
theorem signedBornPos : 0 ≤[univ] signedBorn M T := by
  rw [VectorMeasure.restrict_univ,VectorMeasure.restrict_univ]
  intro S hs
  rw [signedBornReal]
  exact (Complex.nonneg_iff.mp (positivePair (M.positive S hs) hp)).1

def bornMeasure {T : CMatrix ι} (hp : T.PosSemidef) : Measure Y :=
  (signedBorn M T).toMeasureOfZeroLE univ MeasurableSet.univ (signedBornPos M hp)

theorem bornFinite : IsFiniteMeasure (bornMeasure M hp) := by
  unfold bornMeasure
  infer_instance

attribute [instance] bornFinite

theorem bornReal {S : Set Y} (hs : MeasurableSet S) :
    (bornMeasure M hp).real S = (M.effect S * T).trace.re := by
  rw [bornMeasure,SignedMeasure.toMeasureOfZeroLE_real_apply _ _ _ hs,univ_inter,signedBornReal]

theorem bornValue {S : Set Y} (hs : MeasurableSet S) :
    bornMeasure M hp S = ENNReal.ofReal (M.effect S * T).trace.re := by
  rw [← bornReal M hp hs,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem bornProb (ht : T.trace = 1) : IsProbabilityMeasure (bornMeasure M hp) := by
  constructor
  rw [bornValue M hp MeasurableSet.univ,M.total,Matrix.one_mul,ht,Complex.one_re,ENNReal.ofReal_one]

variable [MeasurableSpace A] {F : A → CMatrix ι}

def bornKernel (hF : Measurable F) (hP : ∀ a, (F a).PosSemidef) : Kernel A Y where
  toFun a := bornMeasure M (hP a)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun S hs => ?_
    simp only [fun a => bornValue M (hP a) hs]
    exact ((pairRe (M.effect S)).continuous_of_finiteDimensional.measurable.comp hF).ennreal_ofReal

theorem bornMarkov (hF : Measurable F) (hP : ∀ a, (F a).PosSemidef)
    (ht : ∀ a, (F a).trace = 1) : IsMarkovKernel (bornKernel M hF hP) :=
  ⟨fun a => bornProb M (hP a) (ht a)⟩

theorem bornKernelValue (hF : Measurable F) (hP : ∀ a, (F a).PosSemidef) (a : A)
    {S : Set Y} (hs : MeasurableSet S) :
    bornKernel M hF hP a S = ENNReal.ofReal (M.effect S * F a).trace.re := bornValue M (hP a) hs

omit [Fintype ι] in
theorem copiesMeas (hF : Measurable F) (n : ℕ) : Measurable (fun a => tensorPowMatrix (F a) n) := by
  apply Measurable.of_eval_matrix
  intro i j
  simp_rw [copiesEntry]
  exact Finset.measurable_prod _ fun _ _ => hF.eval_matrix

end
end TrimmedKeyl487
