import Papers.TrimmedKeyl487.GUELaw

open QIT Matrix MeasureTheory ProbabilityTheory WithLp
open scoped Matrix.Norms.Operator RealInnerProductSpace NNReal
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

theorem gaussianSqLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ)
    (hg : Measurable g) (v : ℝ≥0) (he : μ.map g = gaussianReal 0 v) :
    Integrable (fun x => g x ^ 2) μ ∧ (∫ x, g x ^ 2 ∂μ) = v := by
  have hc : Measurable (fun t : ℝ => t^2) := by fun_prop
  have hi : Integrable (fun t : ℝ => t^2) (μ.map g) := by
    rw [he]
    exact (IsGaussian.memLp_two_id (μ := gaussianReal 0 v)).integrable_sq
  refine ⟨(integrable_map_measure hc.aestronglyMeasurable hg.aemeasurable).mp hi,?_⟩
  rw [← integral_map hg.aemeasurable hc.aestronglyMeasurable,he]
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hv
  simpa only [integral_id_gaussianReal,sub_zero] using hv

theorem gueReadMeasurable (i : Fin m × Fin m) :
    Measurable (fun A : CMatrix (Fin m) => hermRead A i) :=
  (PiLp.continuous_apply 2 _ i).measurable.comp hermProjection.continuous_of_finiteDimensional.measurable

theorem gueReadLaw (i : Fin m × Fin m) :
    (gueLaw m).map (fun A => hermRead A i) = gaussianReal 0 (m : ℝ≥0)⁻¹ := by
  have hc : Measurable (fun A : CMatrix (Fin m) => ofLp (hermRead A)) :=
    Measurable.of_eval gueReadMeasurable
  rw [show (fun A : CMatrix (Fin m) => hermRead A i) =
    Function.eval i ∘ (fun A => ofLp (hermRead A)) from rfl,
    ← Measure.map_map (measurable_pi_apply i) hc,gueCoordLaw]
  exact (measurePreserving_eval (fun _ : Fin m × Fin m => gaussianReal 0 (m : ℝ≥0)⁻¹) i).map_eq

theorem gueReadSecond (i : Fin m × Fin m) :
    Integrable (fun A => hermRead A i ^ 2) (gueLaw m) ∧
    (∫ A, hermRead A i ^ 2 ∂gueLaw m) = 1 / (m : ℝ) := by
  simpa only [NNReal.coe_inv,NNReal.coe_natCast,one_div] using
    gaussianSqLaw _ _ (gueReadMeasurable i) _ (gueReadLaw i)

theorem hermEntryNorm {A : CMatrix (Fin m)} (ha : A.IsHermitian) (i j : Fin m) :
    ‖A i j‖^2 = (hermRead A (i,j) ^ 2 + hermRead A (j,i) ^ 2) / 2 := by
  have he := hermPairEntry (hermRead A) (hermRead A) i j
  rw [hermOfRead ha,← ha.apply j i,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq] at he
  simpa only [sq] using he

theorem gueEntrySecond (i j : Fin m) :
    Integrable (fun A => ‖A i j‖^2) (gueLaw m) ∧
    (∫ A, ‖A i j‖^2 ∂gueLaw m) = 1 / (m : ℝ) := by
  have he : (fun A : CMatrix (Fin m) => ‖A i j‖^2) =ᵐ[gueLaw m]
      (fun A => (hermRead A (i,j)^2 + hermRead A (j,i)^2) / 2) :=
    (gueHermitianAE m).mono fun _ h => hermEntryNorm h i j
  obtain ⟨hi,hx⟩ := gueReadSecond (i,j)
  obtain ⟨hj,hy⟩ := gueReadSecond (j,i)
  refine ⟨((hi.add hj).div_const 2).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_div,integral_add hi hj,hx,hy]
  ring

theorem gueTraceSquare (hm : 0 < m) :
    Integrable (fun A => (A*A).trace.re) (gueLaw m) ∧
    (∫ A, (A*A).trace.re ∂gueLaw m) = m := by
  have he : (fun A : CMatrix (Fin m) => (A*A).trace.re) =ᵐ[gueLaw m]
      (fun A => ∑ i, hermRead A i ^ 2) := by
    filter_upwards [gueHermitianAE m] with A ha
    rw [← EuclideanSpace.real_norm_sq_eq,← hermSquare,hermOfRead ha]
  refine ⟨(integrable_finsetSum Finset.univ (fun i _ => (gueReadSecond i).1)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => (gueReadSecond i).1)]
  simp only [(gueReadSecond _).2,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  have ht : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  field_simp

theorem gueTraceZero (m : ℕ) :
    Integrable (fun A => A.trace.re) (gueLaw m) ∧ (∫ A, A.trace.re ∂gueLaw m) = 0 := by
  have hc : Measurable (fun A : CMatrix (Fin m) => A.trace.re) :=
    (realTrace (Fin m)).continuous_of_finiteDimensional.measurable
  have he := gueFunctionalLaw (1 : CMatrix (Fin m)) isHermitian_one
  simp only [Matrix.one_mul] at he
  have hi : Integrable id ((gueLaw m).map (fun A => A.trace.re)) := by
    rw [he]
    exact IsGaussian.integrable_id
  refine ⟨(integrable_map_measure hi.aestronglyMeasurable hc.aemeasurable).mp hi,?_⟩
  have hh := integral_map hc.aemeasurable hi.aestronglyMeasurable
  simp only [he,id_eq,integral_id_gaussianReal] at hh
  exact hh.symm

end
end TrimmedKeyl487
