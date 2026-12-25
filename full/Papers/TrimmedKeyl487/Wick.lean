import Papers.TrimmedKeyl487.CrossPairs

open QIT Matrix MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def wickTerm (i j k l : Fin f) (X : CMatrix (Fin (2*f))) :=
  crossPair (i,k) (j,k) X * crossPair (j,l) (i,l) X

theorem wickIntegrable (i j k l : Fin f) : Integrable (wickTerm i j k l) (gueLaw (2*f)) :=
  (crossPairLp (i,k) (j,k)).integrable_mul (crossPairLp (j,l) (i,l))

theorem wickDifferentColumns (i j k l : Fin f) (hkl : k ≠ l) :
    (∫ X, wickTerm i j k l X ∂gueLaw (2*f)) =
      if i = j then (crossVariance f : ℂ)^2 else 0 := by
  have he := disjointPairMean (i,k) (j,k) (j,l) (i,l)
    (by simp [hkl]) (by simp [hkl]) (by simp [hkl]) (by simp [hkl])
  unfold wickTerm
  rw [he,crossPairMean,crossPairMean]
  by_cases h : i = j
  · simp [h,sq]
  · simp [h,Ne.symm h]

theorem wickSameColumn (i j k : Fin f) (hij : i ≠ j) :
    (∫ X, wickTerm i j k k X ∂gueLaw (2*f)) = (crossVariance f : ℂ)^2 := by
  have he := disjointPairMean (i,k) (i,k) (j,k) (j,k)
    (by simp [hij]) (by simp [hij]) (by simp [hij]) (by simp [hij])
  have ht (X : CMatrix (Fin (2*f))) :
      wickTerm i j k k X = crossPair (i,k) (i,k) X * crossPair (j,k) (j,k) X := by
    unfold wickTerm crossPair
    ring
  simp only [ht,he,crossPairMean,ite_true,sq]

theorem wickMean (i j k l : Fin f) :
    (∫ X, wickTerm i j k l X ∂gueLaw (2*f)) =
      (if i = j then (crossVariance f : ℂ)^2 else 0) +
      (if k = l then (crossVariance f : ℂ)^2 else 0) := by
  by_cases hkl : k = l
  · subst l
    by_cases hij : i = j
    · subst j
      unfold wickTerm
      rw [doublePairMean]
      simp only [ite_true,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow]
      ring
    · rw [wickSameColumn i j k hij,ite_eq_right hij,ite_eq_left rfl,zero_add]
  · rw [wickDifferentColumns i j k l hkl,ite_eq_right hkl,add_zero]

theorem wickRealMean (i j k l : Fin f) :
    (∫ X, (wickTerm i j k l X).re ∂gueLaw (2*f)) =
      (if i = j then crossVariance f^2 else 0) + (if k = l then crossVariance f^2 else 0) := by
  have hh := congrArg Complex.re (wickMean i j k l)
  have hi : (∫ X, (wickTerm i j k l X).re ∂gueLaw (2*f)) =
      (∫ X, wickTerm i j k l X ∂gueLaw (2*f)).re := integral_re (wickIntegrable i j k l)
  rw [hi]
  simpa only [Complex.add_re,apply_ite Complex.re,← Complex.ofReal_pow,Complex.ofReal_re,
    Complex.zero_re] using hh

end
end TrimmedKeyl487
