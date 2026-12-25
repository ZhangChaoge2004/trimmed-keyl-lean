import Papers.TrimmedKeyl487.RSKPull

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

theorem rskFamilyPack (ho : u.Pairwise (· < ·)) (h : RSKFamily f s u S) :
    RSKPack s (u.map f) (rskSize S) := by
  induction u generalizing s S with
  | nil =>
    have he : S = fun _ => ∅ := by
      funext j
      ext b
      simp only [Finset.notMem_empty,iff_false]
      exact fun hb => not_mem_nil (h.mem j b hb)
    rw [he,show rskSize (fun _ : Fin k => (∅ : Finset ι)) = 0 by simp [rskSize]]
    exact .nil _
  | cons a u ih =>
    obtain ⟨ha,hu⟩ := pairwise_cons.mp ho
    rw [map_cons]
    by_cases he : ∃ i, a ∈ S i
    · obtain ⟨i,hi⟩ := he
      rw [rskRemoveSize h hi]
      exact .take i (h.below i a hi) (ih hu (rskFamilyPull ha h hi))
    · exact .skip _ (ih hu (rskFamilyDrop h he))

theorem rskPackIffFamily (ho : u.Pairwise (· < ·)) :
    RSKPack s (u.map f) m ↔ ∃ S, RSKFamily f s u S ∧ rskSize S = m :=
  ⟨rskPackFamily ho,by
    rintro ⟨S,h,rfl⟩
    exact rskFamilyPack ho h⟩

end TrimmedKeyl487
