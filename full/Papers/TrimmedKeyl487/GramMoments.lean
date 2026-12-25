import Papers.TrimmedKeyl487.Wick

open QIT Matrix MeasureTheory
namespace TrimmedKeyl487
noncomputable section
variable {f : ℕ}

def gramSecond (W : CMatrix (Fin f)) := (W*Wᴴ).trace.re
def gramFourth (W : CMatrix (Fin f)) := ((W*Wᴴ)^2).trace.re

theorem gramSecondSum (X : CMatrix (Fin (2*f))) :
    gramSecond (crossBlock X) = ∑ i : Fin f, ∑ k : Fin f, ‖crossEntry (i,k) X‖^2 := by
  simp only [gramSecond,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Complex.star_def,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,Complex.normSq_eq_norm_sq,
    crossEntry]

theorem gramFourthSum (X : CMatrix (Fin (2*f))) :
    gramFourth (crossBlock X) =
      ∑ i : Fin f, ∑ j : Fin f, ∑ k : Fin f, ∑ l : Fin f, (wickTerm i j k l X).re := by
  simp only [gramFourth,sq,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,conjTranspose_apply,
    Finset.sum_mul_sum,Complex.re_sum,wickTerm,crossPair,crossEntry]

theorem gramSecondMean (f : ℕ) :
    Integrable (fun X => gramSecond (crossBlock X)) (gueLaw (2*f)) ∧
    (∫ X, gramSecond (crossBlock X) ∂gueLaw (2*f)) = (f:ℝ)^2 * crossVariance f := by
  have hi (i : Fin f) := integrable_finsetSum Finset.univ
    (fun k _ => (crossSecond (i,k)).1)
  simp only [gramSecondSum]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_finsetSum _ (fun k _ => (crossSecond (_,k)).1),(crossSecond _).2]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem deltaSum (f : ℕ) (v : ℝ) :
    (∑ i : Fin f, ∑ j : Fin f, ∑ k : Fin f, ∑ l : Fin f,
      ((if i = j then v else 0) + (if k = l then v else 0))) = 2*(f:ℝ)^3*v := by
  simp [Finset.sum_add_distrib]
  ring

theorem gramFourthMean (f : ℕ) :
    Integrable (fun X => gramFourth (crossBlock X)) (gueLaw (2*f)) ∧
    (∫ X, gramFourth (crossBlock X) ∂gueLaw (2*f)) = 2*(f:ℝ)^3 * crossVariance f^2 := by
  have hr (i j k l : Fin f) : Integrable (fun X => (wickTerm i j k l X).re) (gueLaw (2*f)) :=
    (wickIntegrable i j k l).re
  have hl (i j k : Fin f) := integrable_finsetSum Finset.univ
    (fun l _ => hr i j k l)
  have hk (i j : Fin f) := integrable_finsetSum Finset.univ (fun k _ => hl i j k)
  have hj (i : Fin f) := integrable_finsetSum Finset.univ (fun j _ => hk i j)
  simp only [gramFourthSum]
  refine ⟨integrable_finsetSum _ (fun i _ => hj i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hj i),← deltaSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hk i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum _ (fun k _ => hl i j k)]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ (fun l _ => hr i j k l)]
  simp only [wickRealMean]

theorem normalizedGramMoments (hf : 0 < f) :
    (∫ X, gramSecond (crossBlock X) ∂gueLaw (2*f)) / f = 1/2 ∧
    (∫ X, gramFourth (crossBlock X) ∂gueLaw (2*f)) / f = 1/2 := by
  have hp : 0 < (f:ℝ) := by exact_mod_cast hf
  rw [(gramSecondMean f).2,(gramFourthMean f).2,crossVariance]
  constructor <;> field_simp

end
end TrimmedKeyl487
