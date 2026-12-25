import Papers.TrimmedKeyl487.OURecord
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open MeasureTheory ProbabilityTheory QIT
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {α β : ℝ}

def reflectedPair (a b : ℝ) (p : E × E) := (mixInput a b p,mixInput b (-a) p)

def correlatedPair (a b : ℝ) (p : E × E) := (p.1,mixInput a b p)

theorem reflectedSwap (he : α^2+β^2 = 1) (p : E × E) :
    correlatedPair α β (reflectedPair α β p) = (correlatedPair α β p).swap := by
  simp only [correlatedPair,reflectedPair,mixInput,Prod.swap_prod_mk,smul_add,smul_smul]
  congr 1
  rw [add_add_add_comm,← add_smul,← add_smul,
    show α*α+β*β = 1 by simpa [sq] using he,
    show α*β+β*(-α) = 0 by ring,zero_smul,one_smul,add_zero]

theorem reflectedRotation (ha : 0 ≤ α) (hu : α ≤ 1) :
    reflectedPair (E := E) α (Real.sqrt (1-α^2)) =
      ContinuousLinearMap.rotation (Real.arcsin α) ∘ Prod.swap := by
  funext p
  simp only [reflectedPair,mixInput,Function.comp_apply,ContinuousLinearMap.rotation_apply,
    Real.sin_arcsin (by linarith : -1 ≤ α) hu,Real.cos_arcsin,Prod.fst_swap,Prod.snd_swap]
  exact Prod.ext (add_comm _ _) (add_comm _ _)

theorem standardReflection (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (ha : 0 ≤ α) (hu : α ≤ 1) :
    ((stdGaussian F).prod (stdGaussian F)).map (reflectedPair α (Real.sqrt (1-α^2))) =
      (stdGaussian F).prod (stdGaussian F) := by
  have hm : Measurable (ContinuousLinearMap.rotation (E := F) (Real.arcsin α)) :=
    (ContinuousLinearMap.rotation (E := F) (Real.arcsin α)).continuous.measurable
  rw [reflectedRotation ha hu,← Measure.map_map hm measurable_swap,Measure.prod_swap]
  exact IsGaussian.map_rotation_eq_self (integral_id_stdGaussian (E := F)) _

theorem gueReflection (m : ℕ) (ha : 0 ≤ α) (hu : α ≤ 1) :
    ((gueLaw m).prod (gueLaw m)).map (reflectedPair α (Real.sqrt (1-α^2))) =
      (gueLaw m).prod (gueLaw m) := by
  let b := Real.sqrt (1-α^2)
  have h := (gueContinuous (m := m)).measurable
  have hm : Measurable (reflectedPair (E := CMatrix (Fin m)) α b) :=
    (realMixMeasurable m α b).prodMk (realMixMeasurable m b (-α))
  have hs : Measurable (reflectedPair (E := HermCoords m) α b) :=
    (mixContinuous α b).measurable.prodMk (mixContinuous b (-α)).measurable
  have he : reflectedPair α b ∘ Prod.map gueMatrix gueMatrix =
      Prod.map gueMatrix gueMatrix ∘ reflectedPair (E := HermCoords m) α b := by
    funext p
    exact Prod.ext (gueMix _ _ p) (gueMix _ _ p)
  rw [gueLaw,Measure.map_prod_map _ _ h h,Measure.map_map hm (h.prodMap h),he,
    ← Measure.map_map (h.prodMap h) hs,standardReflection _ ha hu]

theorem gueExchange (m : ℕ) (ha : 0 ≤ α) (hu : α ≤ 1) :
    let b := Real.sqrt (1-α^2)
    let μ := ((gueLaw m).prod (gueLaw m)).map (correlatedPair α b)
    μ.map Prod.swap = μ := by
  let b := Real.sqrt (1-α^2)
  have h : Measurable (correlatedPair (E := CMatrix (Fin m)) α b) :=
    measurable_fst.prodMk (realMixMeasurable m _ _)
  have hm : Measurable (reflectedPair (E := CMatrix (Fin m)) α b) :=
    (realMixMeasurable m α b).prodMk (realMixMeasurable m b (-α))
  have hs : α^2+b^2 = 1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-α^2)]
    ring
  have he : Prod.swap ∘ correlatedPair (E := CMatrix (Fin m)) α b =
      correlatedPair α b ∘ reflectedPair α b := funext fun p => (reflectedSwap hs p).symm
  dsimp only
  rw [Measure.map_map measurable_swap h,he,← Measure.map_map h hm,gueReflection m ha hu]

end
end TrimmedKeyl487
