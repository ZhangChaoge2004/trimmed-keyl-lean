import Papers.TrimmedKeyl487.QRTriangular

open QIT Matrix InnerProductSpace
open scoped ComplexConjugate
namespace TrimmedKeyl487
noncomputable section
variable {d : ℕ} {A : CMatrix (Fin d)}

def qrForm (M Q R : CMatrix (Fin d)) : Prop :=
  Q ∈ unitary (CMatrix (Fin d)) ∧ R.IsUpperTriangular ∧ qrPositive R ∧ Q*R=M

theorem qrFactorization (ha : IsUnit A) : qrForm A (qrQ A) (qrR A) :=
  ⟨qrUnitary ha,qrTriangular A,qrRPositive ha,qrReconstruct ha⟩

end
end TrimmedKeyl487
