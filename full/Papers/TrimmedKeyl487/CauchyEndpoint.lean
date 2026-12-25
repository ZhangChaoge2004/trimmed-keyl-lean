import Papers.TrimmedKeyl487.CauchyFlow

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal Topology
namespace TrimmedKeyl487
noncomputable section

theorem realReflection {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (reflectedPair a (Real.sqrt (1-a^2))) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hm : Measurable (ContinuousLinearMap.rotation (E := ℝ) (Real.arcsin a)) :=
    (ContinuousLinearMap.rotation (E := ℝ) (Real.arcsin a)).continuous.measurable
  rw [reflectedRotation ha hu,← Measure.map_map hm measurable_swap,Measure.prod_swap]
  exact IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1) integral_id_gaussianReal _

def realOUWeight (a b : ℝ) (w : ℝ → ℝ≥0∞) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ z, w (mixInput a b (x,z)) ∂gaussianReal 0 1

theorem realOUlaw {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1) {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    let b := Real.sqrt (1-a^2)
    (((gaussianReal 0 1).withDensity w).prod (gaussianReal 0 1)).map (mixInput a b) =
      (gaussianReal 0 1).withDensity (realOUWeight a b w) := by
  let b := Real.sqrt (1-a^2)
  have he : a^2+b^2=1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-a^2)]
    ring
  have hm : Measurable (mixInput (E:=ℝ) a b) := (mixContinuous _ _).measurable
  have hr : Measurable (reflectedPair (E:=ℝ) a b) :=
    hm.prodMk (mixContinuous b (-a)).measurable
  have hwm := hw.comp hm
  have hd : Measurable (realOUWeight a b w) := hwm.lintegral_prod_right'
  dsimp only
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  erw [prod_withDensity_left hw,lintegral_map hf hm,
    lintegral_withDensity_eq_lintegral_mul _ (hw.comp measurable_fst) (hf.comp hm),
    lintegral_withDensity_eq_lintegral_mul _ hd hf]
  let g := fun p : ℝ × ℝ => w p.1 * f (mixInput a b p)
  have hg : Measurable g := (hw.comp measurable_fst).mul (hf.comp hm)
  let γ := gaussianReal 0 1
  calc
    _ = ∫⁻ p, g (reflectedPair a b p) ∂γ.prod γ := by
      rw [← lintegral_map hg hr,realReflection ha hu]
      rfl
    _ = ∫⁻ p, w (mixInput a b p) * f p.1 ∂γ.prod γ := by
      refine lintegral_congr fun p => ?_
      have hp : mixInput a b (reflectedPair a b p) = p.1 :=
        congrArg Prod.snd (reflectedSwap he p)
      simp only [g,hp]
      rfl
    _ = _ := by
      erw [lintegral_prod _ (hwm.mul (hf.comp measurable_fst)).aemeasurable]
      refine lintegral_congr fun x => ?_
      exact lintegral_mul_const'' (f x) (hwm.comp (measurable_const.prodMk measurable_id)).aemeasurable

def realOUentropy (h : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  klDiv ((gaussianReal 0 1).withDensity
    (realOUWeight (Real.exp (-t)) (Real.sqrt (1-Real.exp (-2*t)))
      (fun x => ENNReal.ofReal (h x)))) (gaussianReal 0 1)

theorem cauchyOUentropy {t : ℝ} (ht : 0 ≤ t) : realOUentropy cauchyWeight t = ⊤ := by
  have ha := Real.exp_pos (-t)
  have hu : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have hs : Real.exp (-2*t) = Real.exp (-t)^2 := by
    rw [show -2*t = -t + -t by ring,Real.exp_add,sq]
  rw [realOUentropy,hs,← realOUlaw ha.le hu
    cauchyWeightSmooth.continuous.measurable.ennreal_ofReal,cauchyWeighted]
  exact flowKLTop ha.ne' _

theorem cauchyNormalized :
    ∫⁻ x, ENNReal.ofReal (cauchyWeight x) ∂gaussianReal 0 1 = 1 := by
  have h := congrArg (fun μ : Measure ℝ => μ Set.univ) cauchyWeighted
  simpa only [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,measure_univ] using h

theorem ouEndpointCounterexample :
    ∃ h : ℝ → ℝ, ContDiff ℝ (WithTop.some ⊤) h ∧ (∀ x, 0 < h x) ∧
      (∫⁻ x, ENNReal.ofReal (h x) ∂gaussianReal 0 1) = 1 ∧
      (∀ t : ℝ, 0 ≤ t → realOUentropy h t = ⊤) ∧
      ¬ Tendsto (realOUentropy h) atTop (𝓝 0) := by
  refine ⟨cauchyWeight,?_,cauchyWeightPos,cauchyNormalized,fun _ ht => cauchyOUentropy ht,?_⟩
  · exact cauchyWeightSmooth
  intro h
  obtain ⟨t,ht,hf⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (h.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top)))).exists
  exact (ne_of_lt hf) (cauchyOUentropy ht)

end
end TrimmedKeyl487
