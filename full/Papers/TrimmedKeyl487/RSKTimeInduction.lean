import Papers.TrimmedKeyl487.RSKInsertTime

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskTimeInduction {w : List (α ×ₗ ℕ)} (hw : w.Pairwise rskEarlier) :
    (rskWord (rskTable w)).Pairwise rskEarlier ∧
    rskForget (rskTable w) = rskTable (w.map rskLetter) := by
  induction w using rskInduct with
  | hn => exact ⟨.nil,rfl⟩
  | hs w x ih =>
    obtain ⟨hp,_,hh⟩ := pairwise_append.mp hw
    obtain ⟨ht,he⟩ := ih hp
    have hx : ∀ a ∈ rskWord (rskTable w), rskEarlier a x := fun a ha =>
      hh a ((rskTablePerm w).mem_iff.mpr ha) x (by simp)
    rw [rskSnoc,map_append,map_singleton,rskSnoc]
    refine ⟨rskInsertTime (rskTableOrder w) (pairwise_append.mpr
      ⟨ht,pairwise_singleton _ _,by simpa using hx⟩),?_⟩
    rw [rskForgetInsert ht hx,he]

end TrimmedKeyl487
