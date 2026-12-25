import Papers.TrimmedKeyl487.RepeatedEffect

open QIT QIT.TensorPower Matrix MeasureTheory Set ProbabilityTheory
open scoped Matrix.Norms.Operator MatrixOrder ComplexOrder ENNReal
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] matrixContinuousENorm
variable {Y : Type} [MeasurableSpace Y] {d n : ℕ} (M : GeneralPOVM Y (Word d n)) (b : ℕ)

theorem repeatTotal :
    (∫ y, repeatDensity M b y ∂Measure.pi (fun _ => traceMeasure M)) = 1 := by
  have h := repeatRectangle M b (fun _ => univ) (fun _ => MeasurableSet.univ)
  simpa only [Set.pi_univ,Measure.restrict_univ,M.total,factorOne,Matrix.submatrix_one_equiv]
    using h

def repeatedPOVM : GeneralPOVM (Fin b → Y) (Word d (b*n)) where
  effect := (Measure.pi (fun _ => traceMeasure M)).withDensityᵥ (repeatDensity M b)
  positive S hs := by
    refine (congrArg Matrix.PosSemidef (withDensityᵥ_apply (repeatIntegrable M b) hs)).mpr ?_
    have hcl : ClosedIciTopology (CMatrix (Word d (b*n))) := inferInstance
    exact Matrix.nonneg_iff_posSemidef.mp
      (@integral_nonneg _ _ _ _ _ _ _ _ _ hcl _ fun y => (repeatPositive M b y).nonneg)
  total := by
    exact (withDensityᵥ_apply (repeatIntegrable M b) MeasurableSet.univ).trans
      (setIntegral_univ.trans (repeatTotal M b))

theorem repeatedRectangle (s : Fin b → Set Y) (hs : ∀ i, MeasurableSet (s i)) :
    (repeatedPOVM M b).effect (univ.pi s) =
      (factorMatrix (fun i => M.effect (s i))).submatrix (copiesByRun d n b) (copiesByRun d n b) :=
  (withDensityᵥ_apply (repeatIntegrable M b) (MeasurableSet.pi Set.countable_univ
    fun i _ => hs i)).trans (repeatRectangle M b s hs)

theorem positiveProduct {I : Type} [Fintype I] {z : I → ℂ} (hp : ∀ i, 0 ≤ z i) :
    ENNReal.ofReal (∏ i, z i).re = ∏ i, ENNReal.ofReal (z i).re := by
  have he : ∏ i, z i = ((∏ i, (z i).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => Complex.ext rfl ?_
    exact (Complex.nonneg_iff.mp (hp i)).2.symm
  rw [he,Complex.ofReal_re]
  exact ENNReal.ofReal_prod_of_nonneg fun i _ => (Complex.nonneg_iff.mp (hp i)).1

theorem repeatedBorn {ρ : CMatrix (Fin d)} (hp : ρ.PosSemidef) :
    stateBorn (repeatedPOVM M b) hp = Measure.pi (fun _ => stateBorn M hp) := by
  let : IsFiniteMeasure (stateBorn M hp) := bornFinite M (tensorPowMatrix_posSemidef hp n)
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [stateBornValue _ hp (MeasurableSet.pi Set.countable_univ fun i _ => hs i),
    repeatedRectangle M b s hs,groupedTrace,positiveProduct
      (fun i => positivePair (M.positive (s i) (hs i)) (tensorPowMatrix_posSemidef hp n))]
  exact Finset.prod_congr rfl fun i _ => (stateBornValue M hp (hs i)).symm

end
end TrimmedKeyl487
