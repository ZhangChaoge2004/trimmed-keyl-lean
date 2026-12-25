import Papers.TrimmedKeyl487.GUEMoments

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Operator RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {m : ℕ}

def mixInput {E : Type} [Add E] [SMul ℝ E] (a b : ℝ) (p : E × E) := a • p.1 + b • p.2

theorem mixContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :
    Continuous (mixInput (E := E) a b) :=
  (continuous_fst.const_smul a).add (continuous_snd.const_smul b)

theorem mixChar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsProbabilityMeasure μ] (a b : ℝ) (t : E) :
    charFun ((μ.prod μ).map (mixInput a b)) t = charFun μ (a • t) * charFun μ (b • t) := by
  rw [charFun_apply,integral_map (mixContinuous a b).aemeasurable (by fun_prop),
    charFun_apply,charFun_apply,← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with p
  simp only [mixInput,inner_add_left,real_inner_smul_left,real_inner_smul_right,
    Complex.ofReal_add,add_mul,Complex.exp_add]

theorem mixStandard {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (a b : ℝ) (h : a^2+b^2 = 1) :
    ((stdGaussian E).prod (stdGaussian E)).map (mixInput a b) = stdGaussian E := by
  apply Measure.ext_of_charFun
  funext t
  rw [mixChar,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  have he : ‖a • t‖^2 + ‖b • t‖^2 = ‖t‖^2 := by
    rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,← add_mul,h,one_mul]
  have hc := congrArg Complex.ofReal he
  push_cast at hc
  congr 1
  linear_combination -hc / 2

theorem gueMix (a b : ℝ) (p : HermCoords m × HermCoords m) :
    mixInput a b (Prod.map gueMatrix gueMatrix p) = gueMatrix (mixInput a b p) := by
  simp only [mixInput,Prod.map_fst,Prod.map_snd,gueMatrix,map_add,map_smul,smul_add]
  rw [smul_comm a (gueScale m),smul_comm b (gueScale m)]

theorem gueMixLaw (m : ℕ) (a b : ℝ) (h : a^2 + b^2 = 1) :
    ((gueLaw m).prod (gueLaw m)).map (mixInput a b) = gueLaw m := by
  have hc := gueContinuous (m := m) |>.measurable
  have hh : Measurable (mixInput (E := CMatrix (Fin m)) a b) := by
    apply Measurable.of_eval_matrix
    intro i j
    exact (measurable_fst.eval_matrix.const_smul a).add (measurable_snd.eval_matrix.const_smul b)
  rw [gueLaw,Measure.map_prod_map _ _ hc hc,Measure.map_map hh (hc.prodMap hc)]
  have he : mixInput a b ∘ Prod.map gueMatrix gueMatrix =
      (gueMatrix (m := m)) ∘ mixInput a b := funext (gueMix a b)
  rw [he,← Measure.map_map hc (mixContinuous a b).measurable,mixStandard a b h]

theorem plantedScale {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1 / 1024) :
    0 < 256*ε ∧ 256*ε ≤ 1/4 ∧ 0 < Real.sqrt (1-(256*ε)^2) ∧
      (256*ε)^2 + Real.sqrt (1-(256*ε)^2)^2 = 1 := by
  have h : 0 < 1-(256*ε)^2 := by nlinarith
  refine ⟨by positivity,by linarith,Real.sqrt_pos.mpr h,?_⟩
  rw [Real.sq_sqrt h.le]
  ring

theorem plantedMarginal (m : ℕ) {ε : ℝ} (he : 0 < ε) (hs : ε ≤ 1 / 1024) :
    ((gueLaw m).prod (gueLaw m)).map (mixInput (256*ε) (Real.sqrt (1-(256*ε)^2))) = gueLaw m :=
  gueMixLaw m _ _ (plantedScale he hs).2.2.2

end
end TrimmedKeyl487
