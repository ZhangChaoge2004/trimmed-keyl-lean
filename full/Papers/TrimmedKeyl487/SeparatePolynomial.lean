import Papers.TrimmedKeyl487.Refresh

open MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem separatePolynomialAE (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (F : (ι → ℝ) → ℂ) (hf : Measurable F)
    (hp : ∀ x i, ∃ p : Polynomial ℂ, ∀ t : ℝ, F (Function.update x i t) = p.eval (t : ℂ))
    (u : ι → ℝ) (hu : F u ≠ 0) :
    ∀ᵐ x ∂Measure.pi (fun _ : ι => μ), F x ≠ 0 := by
  let ν := Measure.pi fun _ : ι => μ
  have hs (s : Finset ι) : ∀ᵐ x ∂ν, F (partialSample s u x) ≠ 0 := by
    induction s using Finset.induction_on with
    | empty =>
      apply Filter.Eventually.of_forall
      intro x
      rw [show partialSample ∅ u x = u by funext j; simp [partialSample]]
      exact hu
    | @insert i s hi ih =>
      have hm : MeasurableSet {x | F (partialSample (insert i s) u x) ≠ 0} :=
        (hf.comp (partialMeasurable _ u)) (measurableSet_singleton (0:ℂ)).compl
      have hν : (ν.prod ν).map (refreshAt i) = ν := refreshLaw μ i
      rw [← hν,ae_map_iff (refreshMeasurable i).aemeasurable hm]
      apply (Measure.ae_prod_iff_ae_ae (refreshMeasurable i hm)).mpr
      filter_upwards [ih] with x hx
      obtain ⟨p,he⟩ := hp (partialSample s u x) i
      have hn : p ≠ 0 := by
        have hy : Function.update (partialSample s u x) i (u i) = partialSample s u x := by
          funext j
          by_cases h : j = i
          · subst j
            simp [partialSample,hi]
          · exact Function.update_of_ne h _ _
        intro hz
        have hh := he (u i)
        rw [hy,hz,Polynomial.eval_zero] at hh
        exact hx hh
      have hb : ∀ᵐ y ∂ν, p.eval (y i : ℂ) ≠ 0 :=
        (Measure.tendsto_eval_ae_ae (μ := fun _ : ι => μ) (i := i)).eventually
          (polynomialRare μ hn)
      filter_upwards [hb] with y hy
      rw [partialRefresh,he]
      exact hy
  filter_upwards [hs Finset.univ] with x hx
  rw [show partialSample Finset.univ u x = x by funext j; simp [partialSample]] at hx
  exact hx

end
end TrimmedKeyl487
