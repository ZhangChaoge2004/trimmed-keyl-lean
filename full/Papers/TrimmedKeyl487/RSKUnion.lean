import Papers.TrimmedKeyl487.RSKPositions

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

theorem rskUnionSize (h : rskPositions w S) :
    (Finset.univ.biUnion S).card = rskSize S := by
  exact Finset.card_biUnion (fun i _ j _ hij => h.1 hij)

theorem rskPackPositions :
    RSKPack (fun _ : Fin k => ⊤) (ofFn w) m ↔
      ∃ S : Fin k → Finset (Fin n), rskPositions w S ∧ (Finset.univ.biUnion S).card = m := by
  rw [ofFn_eq_map,rskPackIffFamily (pairwise_lt_finRange n)]
  refine exists_congr fun S => ?_
  rw [rskPositionsIff]
  exact and_congr_right fun h => by rw [rskUnionSize h]

end TrimmedKeyl487
