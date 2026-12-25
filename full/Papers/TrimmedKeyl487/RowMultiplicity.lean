import Papers.TrimmedKeyl487.RowWeight
import Papers.TrimmedKeyl487.Frame

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ} [NeZero d]

theorem rowMultiplicity (d n : ℕ) [NeZero d] :
    multiplicity (rowLabel d n) = 1 ∧ sectorDim (rowLabel d n) 1 = 1 := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne _)
  let J := frame hd
  have ht : (J * Jᴴ).trace = 1 := by rw [trace_mul_comm,frameIso,trace_one]; simp
  have hr : (J * Jᴴ).rank ≤ 1 := (rank_mul_le_left _ _).trans (rank_le_width J |>.trans_eq
    (Fintype.card_fin 1))
  have h := rowMass n ht hr
  rw [physicalWeight,sectorTrace _ (frameIso hd)] at h
  have hn : multiplicity (rowLabel d n) * sectorDim (rowLabel d n) 1 = 1 := by
    exact_mod_cast h
  have hm : multiplicity (rowLabel d n) = 1 :=
    Nat.dvd_one.mp ⟨_,hn.symm⟩
  rw [hm,one_mul] at hn
  exact ⟨hm,hn⟩

theorem rowTrace (d n : ℕ) [NeZero d] {ρ : CMatrix (Fin d)} (ht : ρ.trace = 1)
    (hr : ρ.rank ≤ 1) : (repAction (rowLabel d n) ρ).trace = 1 := by
  have h := rowMass n ht hr
  rwa [physicalWeight,(rowMultiplicity d n).1,Nat.cast_one,one_mul] at h

end
end TrimmedKeyl487
