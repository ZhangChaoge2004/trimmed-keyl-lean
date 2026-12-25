import Papers.TrimmedKeyl487.EntropyPair
import Papers.TrimmedKeyl487.GUEBlend

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} {B a b c : ℝ}

def stableBlend (μ : Measure E) : Prop :=
  ∀ a b : ℝ, a^2+b^2 = 1 → (μ.prod μ).map (mixInput a b) = μ

def gaussShift (μ : Measure E) (b : ℝ) (h : E → ℝ) (x : E) :=
  ∫ z, h (x + Real.sqrt b • z) ∂μ

def gaussPair (a b : ℝ) (p : E × E) := Real.sqrt a • p.1 + Real.sqrt b • p.2

theorem gaussPairMeasurable (a b : ℝ) :
    Measurable (gaussPair (E := E) a b) :=
  (mixContinuous (Real.sqrt a) (Real.sqrt b)).measurable

theorem gaussShiftWeight (hh : BoundedWeight h B) (μ : Measure E) [IsProbabilityMeasure μ]
    (b : ℝ) : BoundedWeight (gaussShift μ b h) B := by
  have hm : Measurable (fun p : E × E => p.1 + Real.sqrt b • p.2) := by fun_prop
  exact weightProdMean (weightComp hh hm) μ

omit [BorelSpace E] [SecondCountableTopology E] in
theorem gaussShiftZero (μ : Measure E) [IsProbabilityMeasure μ] (h : E → ℝ) :
    gaussShift μ 0 h = h := by
  ext x
  simp [gaussShift]

theorem gaussMerge (hμ : stableBlend μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {g : E → ℝ} (hg : Measurable g) :
    (∫ p, g (gaussPair a b p) ∂μ.prod μ) = ∫ z, g (Real.sqrt (a+b) • z) ∂μ := by
  rcases (add_nonneg ha hb).eq_or_lt with h0|h0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0,hb0,gaussPair]
  let r := Real.sqrt (a+b)
  have hr : 0 < r := Real.sqrt_pos.mpr h0
  have he : (Real.sqrt a / r)^2 + (Real.sqrt b / r)^2 = 1 := by
    rw [div_pow,div_pow,Real.sq_sqrt ha,Real.sq_sqrt hb,← add_div]
    rw [show r^2 = a+b from Real.sq_sqrt h0.le,div_self h0.ne']
  let u := mixInput (E := E) (Real.sqrt a / r) (Real.sqrt b / r)
  have hu : Measurable u := (mixContinuous _ _).measurable
  have hf : Measurable (fun z => g (r • z)) := hg.comp (measurable_id.const_smul r)
  have hi := integral_map (μ := μ.prod μ) hu.aemeasurable hf.aestronglyMeasurable
  rw [show (μ.prod μ).map u = μ from hμ _ _ he] at hi
  have hh (p : E × E) : r • u p = gaussPair a b p := by
    unfold u
    rw [mixInput,smul_add,smul_smul,smul_smul,
      mul_div_cancel₀ _ hr.ne',mul_div_cancel₀ _ hr.ne']
    rfl
  simp only [hh] at hi
  exact hi.symm

theorem gaussShiftAdd (hμ : stableBlend μ) (hh : BoundedWeight h B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (x : E) :
    gaussShift μ a (gaussShift μ b h) x = gaussShift μ (a+b) h x := by
  let g := fun z => h (x+z)
  have hg : BoundedWeight g B := weightComp hh (measurable_const.add measurable_id)
  have hi := weightIntegrable (weightComp hg (gaussPairMeasurable a b)) (μ.prod μ)
  have he := gaussMerge hμ ha hb hg.meas
  rw [integral_prod _ hi] at he
  simpa only [gaussShift,g,gaussPair,add_assoc] using he

end
end TrimmedKeyl487
