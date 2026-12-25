import Papers.TrimmedKeyl487.SingularRead
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def sampledSingular (p : CMatrix (Fin (2*f)) × Fin f) := singularAt (crossBlock p.1) p.2

theorem crossMeasurable : Measurable (crossBlock (f := f)) :=
  Measurable.of_eval_matrix _ fun i j => crossEntryMeasurable (i,j)

theorem sampledSingularMeasurable : Measurable (sampledSingular (f := f)) :=
  measurable_from_prod_countable_left fun i =>
    (singularContinuous i).measurable.comp crossMeasurable

theorem sampledSingularNonneg (p : CMatrix (Fin (2*f)) × Fin f) : 0 ≤ sampledSingular p :=
  singularNonnegative _ _

variable [NeZero f]

def uniformColumn (f : ℕ) [NeZero f] := (PMF.uniformOfFintype (Fin f)).toMeasure

instance uniformColumnProb : IsProbabilityMeasure (uniformColumn f) := by
  unfold uniformColumn
  infer_instance

def sampleLaw (f : ℕ) [NeZero f] := (gueLaw (2*f)).prod (uniformColumn f)

instance sampleLawProb : IsProbabilityMeasure (sampleLaw f) := by
  unfold sampleLaw
  infer_instance

theorem uniformColumnIntegral (g : Fin f → ℝ) :
    (∫ i, g i ∂uniformColumn f) = (∑ i, g i) / f := by
  rw [uniformColumn,PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,← Finset.mul_sum,div_eq_inv_mul]

theorem sampleIntegral {A : Type} [MeasurableSpace A] {μ : Measure A} [SFinite μ]
    {g : A × Fin f → ℝ} (hg : Measurable g) (hn : ∀ p, 0 ≤ g p)
    (hi : Integrable (fun x => ∑ i, g (x,i)) μ) :
    Integrable g (μ.prod (uniformColumn f)) ∧
    (∫ p, g p ∂μ.prod (uniformColumn f)) = (∫ x, ∑ i, g (x,i) ∂μ) / f := by
  have ha : Integrable g (μ.prod (uniformColumn f)) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall (fun _ => Integrable.of_finite),?_⟩
    simp only [Real.norm_eq_abs,abs_of_nonneg (hn _),uniformColumnIntegral]
    exact hi.div_const _
  refine ⟨ha,?_⟩
  rw [integral_prod _ ha]
  simp only [uniformColumnIntegral,integral_div]

theorem sampledSecond :
    Integrable (fun p => sampledSingular p ^ 2) (sampleLaw f) ∧
    (∫ p, sampledSingular p ^ 2 ∂sampleLaw f) = 1/2 := by
  have hi : Integrable (fun X => ∑ i : Fin f, sampledSingular (X,i)^2) (gueLaw (2*f)) := by
    simp only [sampledSingular,singularSecond]
    exact (gramSecondMean f).1
  have he := sampleIntegral (g := fun p => sampledSingular p ^ 2)
    (sampledSingularMeasurable.pow_const _) (fun _ => sq_nonneg _) hi
  refine ⟨he.1,he.2.trans ?_⟩
  simp only [sampledSingular,singularSecond]
  exact (normalizedGramMoments (NeZero.pos f)).1

theorem sampledFourth :
    Integrable (fun p => sampledSingular p ^ 4) (sampleLaw f) ∧
    (∫ p, sampledSingular p ^ 4 ∂sampleLaw f) = 1/2 := by
  have hi : Integrable (fun X => ∑ i : Fin f, sampledSingular (X,i)^4) (gueLaw (2*f)) := by
    simp only [sampledSingular,singularFourth]
    exact (gramFourthMean f).1
  have he := sampleIntegral (g := fun p => sampledSingular p ^ 4)
    (sampledSingularMeasurable.pow_const _) (fun _ => pow_nonneg (sampledSingularNonneg _) 4) hi
  refine ⟨he.1,he.2.trans ?_⟩
  simp only [sampledSingular,singularFourth]
  exact (normalizedGramMoments (NeZero.pos f)).2

end
end TrimmedKeyl487
