import Papers.TrimmedKeyl487.JointTilt
import Papers.TrimmedKeyl487.OUBudget

open QIT MeasureTheory Set InformationTheory ProbabilityTheory
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable (I : Type) [MeasurableSpace I] [Fintype I] [MeasurableSingletonClass I] [Nonempty I]
    {m f n r : ℕ} {Y : Type} [MeasurableSpace Y] {α ε : ℝ}

section
variable (M : GeneralPOVM Y (Word m n)) (t : f < m)

def independentLaw (r : ℕ) :=
  jointRef I (recordPrior M r) (gueLaw m)

def plantedLaw (r : ℕ) (α : ℝ) :=
  jointTilt I (recordPrior M r) (gueLaw m) (ouPosterior M t r α)

theorem queryLawsProb [NeZero m] [NeZero f] (hr : 0 < r) (k : r ≤ f) (ha : 0 ≤ α) (hu : α ≤ 1) :
    IsProbabilityMeasure (independentLaw I M r) ∧ IsProbabilityMeasure (plantedLaw I M t r α) := by
  let := marginalProbability M t.le k hr
  refine ⟨jointRefProb _ _,?_⟩
  exact jointTiltProb _ _ I (ouPosteriorJoint M t r α)
    (b := fun z => max 1 ((sectorDim z.1 m : ℝ) / sectorDim z.1 f))
    (fun z => gueOuBounded (liftedWeightBounded M t r z) α)
    (fun z => ouPosteriorMass M t k z ha hu)

theorem queryLawKL [NeZero m] [NeZero f] (hr : 0 < r) (k : r ≤ f) (ha : 0 ≤ α) (hu : α ≤ 1) :
    klDiv (plantedLaw I M t r α) (independentLaw I M r) =
      ∫⁻ z, ENNReal.ofReal (ouRecordEntropy M t r α z) ∂recordPrior M r := by
  let := marginalProbability M t.le k hr
  exact jointTiltKL _ _ I (ouPosteriorJoint M t r α)
    (b := fun z => max 1 ((sectorDim z.1 m : ℝ) / sectorDim z.1 f))
    (fun z => gueOuBounded (liftedWeightBounded M t r z) α)
    (fun z => ouPosteriorMass M t k z ha hu)

end

theorem plantedKLBudget (M' : GeneralPOVM Y (Word (2*f) n)) (hr : 0 < r) (hk : 2*r ≤ f)
    (he : 0 < ε) (hs : ε ≤ 1/1024) :
    let t' : f < 2*f := by omega
    klDiv (plantedLaw I M' t' r (256*ε)) (independentLaw I M' r) =
      ENNReal.ofReal (∫ z, ouRecordEntropy M' t' r (256*ε) z ∂recordPrior M' r) ∧
    klDiv (plantedLaw I M' t' r (256*ε)) (independentLaw I M' r) ≤
      ENNReal.ofReal (2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r)) := by
  let : NeZero (2*f) := ⟨by omega⟩
  let : NeZero f := ⟨by omega⟩
  let t' : f < 2*f := by omega
  have k : r ≤ f := by omega
  obtain ⟨ha,hb,_⟩ := plantedScale he hs
  have hu : 256*ε ≤ 1 := hb.trans (by norm_num)
  have hi := (ouBudgetAux M' t' hr hk ha.le hu).1
  have hn := ae_of_all (recordPrior M' r) (ouRecordNonneg M' t' k ha.le hu)
  have hh := (queryLawKL I M' t' hr k ha.le hu).trans
    (ofReal_integral_eq_lintegral_ofReal hi hn).symm
  exact ⟨hh,hh.trans_le (ENNReal.ofReal_le_ofReal (plantedEntropyBudget M' hr hk he hs))⟩

end
end TrimmedKeyl487
