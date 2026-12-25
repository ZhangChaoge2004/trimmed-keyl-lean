import Papers.TrimmedKeyl487.KeylMonotone

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

def weightedRead (A B : CMatrix (Fin d)) (t : ℝ) : C(FlagUnitary d,ℝ) :=
  ⟨fun U => TKBounds.sectorRead h B U * flowWeight h A t U,
    (TKBounds.sectorReadContinuous h B).mul (flowWeightContinuous h A t)⟩

def weightedTurn (A B : CMatrix (Fin d)) (t : ℝ) : C(FlagUnitary d,ℝ) :=
  ⟨fun U => TKBounds.sectorDirectional h A B U * flowWeight h A t U,
    (TKBounds.sectorDirectionalContinuous h A B).mul (flowWeightContinuous h A t)⟩

theorem realDonationCast (B : CMatrix (Fin d)) (U : FlagUnitary d) :
    TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) B U.val =
      (TKBounds.sectorRead h B U : ℂ) := by
  have hc (i : Fin d) : ((TKBounds.donationCoefficient h i).re:ℂ) =
      TKBounds.donationCoefficient h i := by rw [TKBounds.donationEndpoints]; simp
  simp [TKBounds.sectorRead,TKBounds.weightedFlagRead,Complex.mul_re,Complex.ofReal_sum,hc]

theorem keylDrift [NeZero d] {A B : CMatrix (Fin d)} (ha : A.IsHermitian)
    (hb : B.IsHermitian) (t : ℝ) :
    modelGen h B * flowL h A t + flowL h A t * modelGen h B =
      (2:ℝ) • keylFunctional h (weightedRead h A B t) -
      t • keylFunctional h (weightedTurn h A B t) := by
  have hx := keylFlow h hb (flowWeightRegular h A t) (flowWeightStable h ha t)
  rw [realWeighted] at hx
  rw [← map_smul,← map_smul,← map_sub]
  refine hx.trans ?_
  let g := (2:ℝ) • weightedRead h A B t - t • weightedTurn h A B t
  refine Eq.trans ?_ (realWeighted h g)
  apply congrArg (keylWeighted h)
  funext U
  rw [realDonationCast,flowWeightDirection]
  simp only [g,weightedRead,weightedTurn,ContinuousMap.sub_apply,ContinuousMap.smul_apply,
    ContinuousMap.coe_mk,smul_eq_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end
end TrimmedKeyl487
