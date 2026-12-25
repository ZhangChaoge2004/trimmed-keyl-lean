import Papers.TrimmedKeyl487.BasisUnitary

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

abbrev CutAmbient := FlagIndices (shortCols h K) × FlagIndices (longCols h K)

theorem cartanCoordinates (Q : unitary (CMatrix (ModelIndex h)))
    (R : unitary (CMatrix (SplitIndex h K))) :
    let V := R.valᴴ * cartan h K * Q.val
    Vᴴ * V = 1 ∧ splitBasis h K * R.val * V = movedBasis h K * Q.val := by
  have hr : R.val * R.valᴴ = 1 := (Unitary.mem_iff.mp R.property).2
  have hq : Q.valᴴ * Q.val = 1 := (Unitary.mem_iff.mp Q.property).1
  dsimp only
  constructor
  · rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R.val R.valᴴ,hr,Matrix.one_mul,
      ← Matrix.mul_assoc (cartan h K)ᴴ (cartan h K),cartanIso,Matrix.one_mul,hq]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (splitBasis h K) R.val,
      hr,Matrix.mul_one,cartanImage]

end
end TrimmedKeyl487
