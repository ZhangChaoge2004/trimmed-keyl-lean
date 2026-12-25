import Papers.TrimmedKeyl487.CrossMoments

open QIT Matrix MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def crossPair (a b : Fin f × Fin f) (X : CMatrix (Fin (2*f))) :=
  crossEntry a X * star (crossEntry b X)

theorem crossPairMeas (a b : Fin f × Fin f) : Measurable (crossPair a b) :=
  (crossEntryMeasurable a).mul ((continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp
    (crossEntryMeasurable b))

theorem crossPairSq (a : Fin f × Fin f) :
    MemLp (fun X => ‖crossEntry a X‖^2) 2 (gueLaw (2*f)) := by
  rw [memLp_two_iff_integrable_sq ((crossSecond a).1.aestronglyMeasurable)]
  simp only [← pow_mul]
  exact (crossFourth a).1

theorem crossPairLp (a b : Fin f × Fin f) : MemLp (crossPair a b) 2 (gueLaw (2*f)) := by
  rw [memLp_two_iff_integrable_sq_norm (crossPairMeas a b).aestronglyMeasurable]
  simp only [crossPair,norm_mul,norm_star,mul_pow]
  exact (crossPairSq a).integrable_mul (crossPairSq b)

theorem crossPairSelf (a : Fin f × Fin f) (X : CMatrix (Fin (2*f))) :
    crossPair a a X = ((‖crossEntry a X‖^2 : ℝ) : ℂ) := by
  rw [crossPair,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem crossPairMean (a b : Fin f × Fin f) :
    (∫ X, crossPair a b X ∂gueLaw (2*f)) = if a = b then (crossVariance f : ℂ) else 0 := by
  by_cases ha : a = b
  · subst b
    simp only [crossPairSelf,integral_complex_ofReal,(crossSecond a).2,ite_true]
  · have hs : Measurable (star : ℂ → ℂ) := continuous_star.measurable
    have hi : IndepFun (crossEntry a) (fun X => star (crossEntry b X)) (gueLaw (2*f)) :=
      ((crossIndependent f).indepFun ha).comp measurable_id hs
    rw [ite_eq_right ha]
    unfold crossPair
    rw [hi.integral_fun_mul_eq_mul_integral (crossEntryMeasurable a).aestronglyMeasurable
      (hs.comp (crossEntryMeasurable b)).aestronglyMeasurable,crossCentered,zero_mul]

theorem disjointPairMean (a b c d : Fin f × Fin f)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    (∫ X, crossPair a b X * crossPair c d X ∂gueLaw (2*f)) =
      (∫ X, crossPair a b X ∂gueLaw (2*f)) * ∫ X, crossPair c d X ∂gueLaw (2*f) := by
  have hm : Measurable (fun p : ℂ × ℂ => p.1 * star p.2) :=
    (continuous_fst.mul continuous_snd.star).measurable
  have h : IndepFun (crossPair a b) (crossPair c d) (gueLaw (2*f)) :=
    ((crossIndependent f).indepFun_prodMk_prodMk crossEntryMeasurable
      a b c d hac had hbc hbd).comp hm hm
  exact h.integral_fun_mul_eq_mul_integral (crossPairMeas a b).aestronglyMeasurable
    (crossPairMeas c d).aestronglyMeasurable

theorem doublePairMean (a : Fin f × Fin f) :
    (∫ X, crossPair a a X * crossPair a a X ∂gueLaw (2*f)) =
      ((2 * crossVariance f^2 : ℝ) : ℂ) := by
  have he (X : CMatrix (Fin (2*f))) : crossPair a a X * crossPair a a X =
      ((‖crossEntry a X‖^4 : ℝ) : ℂ) := by
    rw [crossPairSelf,← Complex.ofReal_mul,← pow_add]
  simp only [he,integral_complex_ofReal,(crossFourth a).2]

end
end TrimmedKeyl487
