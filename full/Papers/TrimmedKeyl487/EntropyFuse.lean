import Papers.TrimmedKeyl487.GaussShift

open MeasureTheory Set
namespace TrimmedKeyl487
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} {B a b c : ℝ}

def entropySection (μ : Measure E) (b : ℝ) (g : E → ℝ) :=
  gaussShift μ b (fun y => entropyIntegrand (g y))

def entropyCurve (μ : Measure E) (h : E → ℝ) (a c : ℝ) :=
  weightEntropy μ (fun x => gaussShift μ c h (Real.sqrt a • x))

omit [SecondCountableTopology E] in
theorem scaledWeight (hh : BoundedWeight h B) (a : ℝ) :
    BoundedWeight (fun x => h (Real.sqrt a • x)) B :=
  weightComp hh (measurable_id.const_smul _)

theorem entropyFuse (hμ : stableBlend μ) (hh : BoundedWeight h B) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Integrable (fun x => entropySection μ b h (Real.sqrt a • x)) μ ∧
    (∫ x, entropySection μ b h (Real.sqrt a • x) ∂μ) =
      weightEntropy μ (fun z => h (Real.sqrt (a+b) • z)) := by
  have hg : Measurable (fun z => entropyIntegrand (h z)) :=
    Real.continuous_mul_log.measurable.comp hh.meas
  have hi := weightEntropyIntegrable (weightComp hh (gaussPairMeasurable a b)) (μ.prod μ)
  refine ⟨hi.integral_prod_left,?_⟩
  have he := gaussMerge hμ ha hb hg
  rw [integral_prod _ hi] at he
  exact he

theorem entropyPairShift (hμ : stableBlend μ) (hh : BoundedWeight h B) (hb : 0 ≤ b) (z : E) :
    2 * entropySection μ b (gaussShift μ b h) z ≤ entropySection μ (b+b) h z +
      entropyIntegrand (gaussShift μ (b+b) h z) := by
  let H := fun p : E × E => h (z + gaussPair b b p)
  have hH : BoundedWeight H B := weightComp hh (measurable_const.add (gaussPairMeasurable b b))
  have hs (p : E × E) : H p.swap = H p := by
    simp only [H,gaussPair,Prod.fst_swap,Prod.snd_swap,add_comm (Real.sqrt b • p.2)]
  have hr : prodMean μ H = fun u => gaussShift μ b h (z + Real.sqrt b • u) := by
    ext u
    simp only [prodMean,H,gaussPair,gaussShift,add_assoc]
  have hg : Measurable (fun y => entropyIntegrand (h (z+y))) :=
    Real.continuous_mul_log.measurable.comp (hh.meas.comp (measurable_const.add measurable_id))
  have he : weightEntropy (μ.prod μ) H = entropySection μ (b+b) h z :=
    gaussMerge hμ hb hb hg
  have hm : (∫ u, prodMean μ H u ∂μ) = gaussShift μ (b+b) h z := by
    rw [hr]
    exact gaussShiftAdd hμ hh hb hb z
  have ht := entropySymmetricPair hH hs μ
  rw [he,hm,hr] at ht
  exact ht

end
end TrimmedKeyl487
