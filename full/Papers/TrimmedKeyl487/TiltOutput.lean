import Papers.TrimmedKeyl487.GUEExchange

open QIT MeasureTheory Set
open scoped ENNReal Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section

theorem tiltedOutput {E : Type} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {T : E × E → E} {R : E × E → E × E} {w : E → ℝ≥0∞}
    (ht : Measurable T) (hr : Measurable R) (hw : Measurable w)
    (hpres : (μ.prod μ).map R = μ.prod μ)
    (hfst : ∀ p, (R p).1 = T p) (hsnd : ∀ p, T (R p) = p.1) :
    ((μ.withDensity w).prod μ).map T =
      μ.withDensity (fun y => ∫⁻ z, w (T (y,z)) ∂μ) := by
  ext S hs
  have hpre : R ⁻¹' (T ⁻¹' S) = S ×ˢ univ := by
    ext p
    simp only [mem_preimage,hsnd,mem_prod,mem_univ,and_true]
  rw [prod_withDensity_left hw,Measure.map_apply ht hs,withDensity_apply _ (ht hs),
    withDensity_apply _ hs]
  have he := setLIntegral_map (μ := μ.prod μ) (ht hs) (hw.comp measurable_fst) hr
  rw [hpres,hpre] at he
  simp only [Function.comp_apply,hfst] at he
  refine he.trans ?_
  rw [setLIntegral_prod (fun p => w (T p)) (hw.comp ht).aemeasurable]
  simp only [setLIntegral_univ]

variable {m : ℕ} {α B : ℝ}

theorem tiltGUE {h : CMatrix (Fin m) → ℝ} (hh : BoundedWeight h B) (ha : 0 ≤ α) (hu : α ≤ 1) :
    let γ := gueLaw m
    let b := Real.sqrt (1-α^2)
    ((γ.withDensity (fun X => ENNReal.ofReal (h X))).prod γ).map (mixInput α b) =
      γ.withDensity (fun Y => ENNReal.ofReal (ouWeight γ α h Y)) := by
  let b := Real.sqrt (1-α^2)
  have he : α^2+b^2 = 1 := by
    unfold b
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1-α^2)]
    ring
  have hr : Measurable (reflectedPair (E := CMatrix (Fin m)) α b) :=
    (realMixMeasurable m α b).prodMk (realMixMeasurable m b (-α))
  have ht := realMixMeasurable m α b
  have hs (p : CMatrix (Fin m) × CMatrix (Fin m)) :
      mixInput α b (reflectedPair α b p) = p.1 :=
    congrArg Prod.snd (reflectedSwap he p)
  have hw := hh.meas.ennreal_ofReal
  have hmain := tiltedOutput ht hr hw (gueReflection m ha hu) (fun _ => rfl) hs
  refine hmain.trans ?_
  congr 1
  funext Y
  have hv := weightComp hh (ht.comp (measurable_const (a := Y) |>.prodMk measurable_id))
  exact (ofReal_integral_eq_lintegral_ofReal (weightIntegrable hv (gueLaw m))
    (Filter.Eventually.of_forall hv.lo)).symm

end
end TrimmedKeyl487
