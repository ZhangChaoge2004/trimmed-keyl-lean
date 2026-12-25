import Papers.TrimmedKeyl487.QRDensityDerivative

open QIT Matrix NormedSpace
open TKBounds (planeReal planeImag flagConjugate rightFlagDerivative realCoefficient imagCoefficient)
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {B : CMatrix (Fin d)} (U : FlagUnitary d)

theorem qrPlanes (hb : B.IsHermitian) :
    qrX B U = ∑ i, ∑ j, if i < j then
      (flagConjugate B U.val j i).re • planeReal i j +
      (flagConjugate B U.val j i).im • planeImag i j else 0 := by
  rw [qrTangentValue B U hb]
  exact (TKBounds.qrTangentPlaneSum _ (rotatedHerm hb U)).symm

theorem qrPlaneEntries (H : CMatrix (Fin d)) {i j : Fin d} (hij : i < j) :
    (H*planeReal i j-planeReal i j*H) j i = H j j-H i i ∧
    (H*planeImag i j-planeImag i j*H) j i = Complex.I*(H j j-H i i) := by
  simp [planeReal,planeImag,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_add,Matrix.add_mul,
    hij.ne,hij.ne']
  ring

end
end TrimmedKeyl487
