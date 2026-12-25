import Papers.TrimmedKeyl487.CrossJoint

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section

theorem complexNormalZero (v : ℝ≥0) : (∫ z, z ∂complexNormal v) = 0 := by
  let μ := gaussianReal 0 v
  let N := fun x : ℝ => -x
  have hn : Measurable N := measurable_id.neg
  have he : μ.map N = μ := by simp only [μ,N,gaussianReal_map_neg,neg_zero]
  have hp : (μ.prod μ).map (Prod.map N N) = μ.prod μ := by
    rw [← Measure.map_prod_map μ μ hn hn,he]
  have hm : Measurable complexSample := complexSampleContinuous.measurable
  have hs : (fun p => complexSample (Prod.map N N p)) = fun p => -complexSample p := by
    funext p
    apply Complex.ext <;> simp [complexSample,N]
  have hi := integral_map (μ := μ.prod μ) (hn.prodMap hn).aemeasurable hm.aestronglyMeasurable
  rw [hp,hs,integral_neg] at hi
  rw [complexNormal,integral_map hm.aemeasurable (measurable_id' (α := ℂ)).aestronglyMeasurable]
  change (∫ x, complexSample x ∂μ.prod μ) = 0
  linear_combination hi / 2

theorem complexSampleNorm (p : ℝ × ℝ) : ‖complexSample p‖ ^ 2 = (p.1^2 + p.2^2)/2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [complexSample]
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  linear_combination (p.1^2+p.2^2)/4 * h

theorem complexSamplePower (p : ℝ × ℝ) :
    ‖complexSample p‖^4 = (p.1^4 + p.2^4 + 2*(p.1^2*p.2^2))/4 := by
  rw [show 4 = 2*2 from rfl,pow_mul,complexSampleNorm]
  ring

theorem complexNormalFourth (v : ℝ≥0) :
    Integrable (fun z : ℂ => ‖z‖^4) (complexNormal v) ∧
      (∫ z : ℂ, ‖z‖^4 ∂complexNormal v) = 2*(v:ℝ)^2 := by
  let μ := gaussianReal 0 v
  have hm : Measurable (fun z : ℂ => ‖z‖^4) := by fun_prop
  have hh := complexSampleContinuous.measurable
  obtain ⟨hi,hs⟩ := normalFourth v
  obtain ⟨hj,ht⟩ := gaussianSqLaw μ (fun x => x) measurable_id v Measure.map_id
  have ha := hi.comp_fst μ
  have hb := hi.comp_snd μ
  have hc := (hj.mul_prod hj).const_mul 2
  rw [complexNormal,integrable_map_measure hm.aestronglyMeasurable hh.aemeasurable,
    integral_map hh.aemeasurable hm.aestronglyMeasurable]
  simp only [Function.comp_def,complexSamplePower]
  refine ⟨(((ha.add hb).add hc).div_const 4),?_⟩
  rw [integral_div,integral_add (ha.fun_add hb) hc,integral_add ha hb,integral_const_mul,
    integral_prod_mul (fun x : ℝ => x^2) (fun x : ℝ => x^2),
    integral_fun_fst (fun x : ℝ => x^4),integral_fun_snd (fun x : ℝ => x^4)]
  simp only [μ] at ht
  simp only [μ,probReal_univ,one_smul,hs,ht]
  ring

end
end TrimmedKeyl487
