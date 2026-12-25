import Papers.TrimmedKeyl487.RSKFamilyPack
import Mathlib.Data.List.FinRange

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α] {n k m : ℕ}
variable {w : Fin n → α} {S : Fin k → Finset (Fin n)}

def rskPositions (w : Fin n → α) (S : Fin k → Finset (Fin n)) : Prop :=
  _root_.Pairwise (fun i j => Disjoint (S i) (S j)) ∧
  ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a < b → w b < w a

theorem rskPositionsIff :
    RSKFamily w (fun _ => ⊤) (finRange n) S ↔ rskPositions w S := by
  constructor
  · intro h
    exact ⟨fun ⦃i j⦄ hij => Finset.disjoint_left.mpr fun ⦃a⦄ ha hb => hij (h.unique i j a ha hb),
      h.desc⟩
  · rintro ⟨hd,hc⟩
    refine ⟨fun _ a _ => mem_finRange a,fun _ a _ => WithTop.coe_lt_top _,hc,?_⟩
    intro i j a ha hb
    exact Classical.byContradiction fun hij => Finset.disjoint_left.mp (hd hij) ha hb

end TrimmedKeyl487
