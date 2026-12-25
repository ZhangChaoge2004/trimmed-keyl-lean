import Papers.TrimmedKeyl487.CartanCoordinates

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k : ℕ} (h : Fin k → Fin (d+1)) (K : ℕ)

theorem cartanBasis (A : Matrix (CutAmbient h K) (ModelIndex h) ℂ)
    (B : Matrix (CutAmbient h K) (SplitIndex h K) ℂ)
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (hA : movedBasis h K * (movedBasis h K)ᴴ = A * Aᴴ)
    (hB : splitBasis h K * (splitBasis h K)ᴴ = B * Bᴴ) :
    ∃ (Q : unitary (CMatrix (ModelIndex h))) (R : unitary (CMatrix (SplitIndex h K))),
      A = movedBasis h K * Q.val ∧ B = splitBasis h K * R.val ∧
      (∃! V : Matrix (SplitIndex h K) (ModelIndex h) ℂ, B * V = A) ∧
      (∀ V : Matrix (SplitIndex h K) (ModelIndex h) ℂ,
        B * V = A ↔ V = R.valᴴ * cartan h K * Q.val) ∧
      (Bᴴ * A)ᴴ * (Bᴴ * A) = 1 := by
  obtain ⟨Q,hq,_⟩ := basisUnitary (movedIso h K) ha hA
  obtain ⟨R,hr,_⟩ := basisUnitary (splitIso h K) hb hB
  let T := R.valᴴ * cartan h K * Q.val
  have ht : B * T = A := by rw [hr,hq]; exact (cartanCoordinates h K Q R).2
  have hv (V : Matrix (SplitIndex h K) (ModelIndex h) ℂ) (he : B * V = A) :
      Bᴴ * A = V := by rw [← he,← Matrix.mul_assoc,hb,Matrix.one_mul]
  have hu (V) (he : B * V = A) : V = T := (hv V he).symm.trans (hv T ht)
  refine ⟨Q,R,hq,hr,⟨T,ht,hu⟩,fun V => ⟨hu V,fun he => by rw [he]; exact ht⟩,?_⟩
  rw [hv T ht]
  exact (cartanCoordinates h K Q R).1

end
end TrimmedKeyl487
