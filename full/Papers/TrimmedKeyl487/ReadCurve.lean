import Papers.TrimmedKeyl487.DonationExpectation

open QIT Matrix MeasureTheory MeasureTheory.Measure TopologicalSpace
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1))

theorem readCurve (A : CMatrix (Fin d)) {D : CMatrix (Fin d)} (hd : D.IsHermitian)
    (U : FlagUnitary d) :
    HasDerivAt (fun s => TKBounds.sectorRead h A (flagCurve hd U s))
      (TKBounds.sectorDirectional h A D U) 0 := by
  let g := TKBounds.weightedFlagRead (TKBounds.donationCoefficient h) A
  have he := extensionDerivative hd (fun V => g V.val) (TKBounds.weightedReadSmooth _ A)
    (fun _ => rfl) U
  rw [TKBounds.donatedReadDerivative h A D hd.eq U] at he
  have hp := HasFDerivAt.comp_hasDerivAt 0 Complex.reCLM.hasFDerivAt he
  simpa only [Function.comp_def,g,Complex.reCLM_apply,Complex.ofReal_re,
    TKBounds.sectorRead,TKBounds.sectorDirectional] using hp

theorem rotatedHerm {A : CMatrix (Fin d)} (ha : A.IsHermitian) (U : FlagUnitary d) :
    TKBounds.Herm (TKBounds.flagConjugate A U.val) := by
  have hs : star (TKBounds.flagConjugate A U.val) = TKBounds.flagConjugate A U.val := by
    simp [TKBounds.flagConjugate,star_mul,ha.eq,Matrix.star_eq_conjTranspose,Matrix.mul_assoc]
  exact fun i j => (congrFun (congrFun hs j) i).symm

end
end TrimmedKeyl487
