import Papers.TrimmedKeyl487.QRCommutator

open QIT Matrix NormedSpace
open TKBounds (planeReal planeImag flagConjugate rightFlagDerivative realCoefficient imagCoefficient)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)} (U : FlagUnitary d)

def qrDivergence (B : CMatrix (Fin d)) (U : FlagUnitary d) :=
  ∑ i, ∑ j, if i < j then
    rightFlagDerivative (realCoefficient B i j) (planeReal i j) U.val +
    rightFlagDerivative (imagCoefficient B i j) (planeImag i j) U.val else 0

theorem qrDivergenceSum (hb : B.IsHermitian) :
    qrDivergence B U = 2 * ∑ i, ∑ j, if i < j then
      flagConjugate B U.val j j - flagConjugate B U.val i i else 0 := by
  have he (i : Fin d) : ((flagConjugate B U.val i i).re:ℂ) = flagConjugate B U.val i i :=
    Complex.conj_eq_iff_re.mp (rotatedHerm hb U i i).symm
  rw [qrDivergence]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · obtain ⟨hx,hy⟩ := TKBounds.unitaryDivergencePair B U i j hij
    simp only [hij,ite_true,hx,hy,Complex.ofReal_sub,he,two_mul]
  · simp [hij]

theorem qrDivergenceStaircase (hb : B.IsHermitian) :
    qrDivergence B U = -2 * ∑ i,
      ((d:ℂ)-1-2*(i.val:ℂ)) * flagConjugate B U.val i i := by
  rw [qrDivergenceSum U hb,TKBounds.staircaseSum (fun i => flagConjugate B U.val i i),
    Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end
end TrimmedKeyl487
