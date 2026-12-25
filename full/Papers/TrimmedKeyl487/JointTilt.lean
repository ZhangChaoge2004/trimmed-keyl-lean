import Papers.TrimmedKeyl487.MarkedPair

open MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {A X : Type} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) (μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem klWeightEq {g : X → ℝ} {B : ℝ} (hg : BoundedWeight g B)
    (ho : (∫ x, g x ∂μ) = 1) :
    (∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂μ) = ENNReal.ofReal (weightEntropy μ g) := by
  have hi := weightEntropyIntegrable hg μ
  have hc : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const 1
  have hj := weightIntegrable hg μ
  have ht : Integrable (fun x => klFun (g x)) μ := (hi.add hc).sub hj
  rw [← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ fun x => klFun_nonneg (hg.lo x))]
  change ENNReal.ofReal (∫ x, entropyIntegrand (g x) + 1 - g x ∂μ) = _
  rw [integral_sub (f := fun x => entropyIntegrand (g x) + 1) (hi.add hc) hj,integral_add hi hc,ho]
  simp [weightEntropy]

theorem klDensityEq {g : X → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hp : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (g x)))) :
    klDiv (μ.withDensity (fun x => ENNReal.ofReal (g x))) μ =
      ∫⁻ x, ENNReal.ofReal (klFun (g x)) ∂μ := by
  rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous _ _)]
  apply lintegral_congr_ae
  filter_upwards [Measure.rnDeriv_withDensity μ hg.ennreal_ofReal] with x hx
  rw [hx,ENNReal.toReal_ofReal (hn x)]

variable (I : Type) [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I] [Nonempty I]
    {w : A → X → ℝ} {b : A → ℝ}

def jointTilt (I : Type) [MeasurableSpace I] [Fintype I] (ν : Measure A) (μ : Measure X)
    (w : A → X → ℝ) : Measure (I × A × (I → X)) :=
  (jointRef I ν μ).withDensity (fun p => ENNReal.ofReal (w p.2.1 (p.2.2 p.1)))

theorem jointTiltProb (hw : Measurable (fun p : A × X => w p.1 p.2))
    (hb : ∀ a, BoundedWeight (w a) (b a)) (hn : ∀ a, (∫ x, w a x ∂μ) = 1) :
    IsProbabilityMeasure (jointTilt I ν μ w) := by
  constructor
  rw [jointTilt,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  refine (markedMean (I := I) ν μ hw.ennreal_ofReal).trans ?_
  have he (a : A) : (∫⁻ x, ENNReal.ofReal (w a x) ∂μ) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (weightIntegrable (hb a) μ)
      (ae_of_all _ (hb a).lo),hn a,ENNReal.ofReal_one]
  simp only [he,lintegral_const,measure_univ,mul_one]

theorem jointTiltKL (hw : Measurable (fun p : A × X => w p.1 p.2))
    (hb : ∀ a, BoundedWeight (w a) (b a)) (hn : ∀ a, (∫ x, w a x ∂μ) = 1) :
    klDiv (jointTilt I ν μ w) (jointRef I ν μ) =
      ∫⁻ a, ENNReal.ofReal (weightEntropy μ (w a)) ∂ν := by
  have hm : Measurable (fun p : I × A × (I → X) => w p.2.1 (p.2.2 p.1)) := hw.comp markedMeas
  refine (klDensityEq _ hm (fun p => (hb p.2.1).lo _) (jointTiltProb ν μ I hw hb hn)).trans ?_
  refine (markedMean (I := I) ν μ (measurable_klFun.comp hw).ennreal_ofReal).trans ?_
  exact lintegral_congr fun a => klWeightEq μ (hb a) (hn a)

end
end TrimmedKeyl487
