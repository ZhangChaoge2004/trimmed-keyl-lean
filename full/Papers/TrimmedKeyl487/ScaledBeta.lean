import Papers.TrimmedKeyl487.DensityMap

open MeasureTheory ProbabilityTheory QIT Matrix Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} [NeZero (2*s)] {P : CMatrix (Fin (2*s))}

theorem scaledBeta {a t u c : ℝ} (ha : 0 < a) (ht : 0 < a+t) (hu : 0 < a+u)
    (hc : 0 ≤ c) (h : c * betaRatio a a t u = 1) :
    (betaMeasure a a).withDensity (fun x => ENNReal.ofReal (c * betaWeight t u x)) =
      betaMeasure (a+t) (a+u) := by
  rw [scaleDensityReal hc,betaTilt ha ha ht hu,smul_smul,← ENNReal.ofReal_mul hc,h,
    ENNReal.ofReal_one,one_smul]

theorem mapScaledBeta {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}
    {a t u c : ℝ} (hm : Measurable X) (hl : μ.map X = betaMeasure a a)
    (ha : 0 < a) (ht : 0 < a+t) (hu : 0 < a+u)
    (hc : 0 ≤ c) (h : c * betaRatio a a t u = 1) :
    (μ.withDensity (fun x => ENNReal.ofReal (c * betaWeight t u (X x)))).map X =
      betaMeasure (a+t) (a+u) := by
  have hw : Measurable (fun z => c * betaWeight t u z) :=
    measurable_const.mul (betaWeightMeas t u)
  rw [mapDensityAlong hm hw,hl,scaledBeta ha ht hu hc h]

end
end TrimmedKeyl487
