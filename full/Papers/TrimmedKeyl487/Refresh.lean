import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.LinearAlgebra.Vandermonde

open MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {ι : Type} [DecidableEq ι]

def refreshAt (i : ι) (p : (ι → ℝ) × (ι → ℝ)) := Function.update p.1 i (p.2 i)

theorem refreshMeasurable (i : ι) : Measurable (refreshAt i) :=
  measurable_update'.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem refreshLaw [Fintype ι] (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ι) :
    let ν := Measure.pi fun _ : ι => μ
    (ν.prod ν).map (refreshAt i) = ν := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι
  have ht := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι (fun _ => μ) (fun _ => μ)
  let f (j : ι) : ℝ × ℝ → ℝ := if j = i then Prod.snd else Prod.fst
  have hf (j : ι) : MeasurePreserving (f j) (μ.prod μ) μ := by
    unfold f
    split
    · exact measurePreserving_snd
    · exact measurePreserving_fst
  have he : refreshAt i ∘ e = fun x j => f j (x j) := by
    funext x j
    by_cases h : j = i
    · subst j
      simp only [Function.comp_apply,refreshAt,Function.update_self,f,ite_true]
      rfl
    · simp only [Function.comp_apply,refreshAt,Function.update_of_ne h,f,ite_eq_right h]
      rfl
  dsimp only
  rw [← ht.map_eq,Measure.map_map (refreshMeasurable i) ht.measurable,he,
    Measure.pi_map_pi (f := f) (fun j => (hf j).measurable.aemeasurable)]
  simp only [fun j => (hf j).map_eq]

def partialSample (s : Finset ι) (u x : ι → ℝ) : ι → ℝ := fun i => if i ∈ s then x i else u i

theorem partialMeasurable (s : Finset ι) (u : ι → ℝ) : Measurable (partialSample s u) := by
  apply Measurable.of_eval
  intro i
  by_cases h : i ∈ s
  · simpa only [partialSample,ite_eq_left h] using (measurable_pi_apply (X := fun _ : ι => ℝ) i)
  · simp only [partialSample,ite_eq_right h]
    exact measurable_const

theorem partialRefresh (s : Finset ι) (i : ι) (u x y : ι → ℝ) :
    partialSample (insert i s) u (refreshAt i (x,y)) =
      Function.update (partialSample s u x) i (y i) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [partialSample,refreshAt]
  · simp [partialSample,refreshAt,h]

theorem polynomialRare (μ : Measure ℝ) [NullSingletonClass μ] {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᵐ (x : ℝ) ∂μ, p.eval (x : ℂ) ≠ 0 := by
  have ht : {x : ℝ | p.eval (x : ℂ) = 0}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hp).preimage Complex.ofReal_injective.injOn
  rw [ae_iff]
  simp only [not_not]
  exact ht.measure_zero μ

end
end TrimmedKeyl487
