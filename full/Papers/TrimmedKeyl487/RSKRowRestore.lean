import Papers.TrimmedKeyl487.RSKCutUnique

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskRowRestore {x z : α} {r s : List α} (hr : r.Pairwise (· ≤ ·))
    (hs : s.Pairwise (· ≤ ·)) (ho : (rskRow x r).1 = (rskRow z s).1)
    (he : (rskRow x r).2 = (rskRow z s).2) : x = z ∧ r = s := by
  cases h : (rskRow x r).1 with
  | none =>
    rw [(rskRowNone h).2,(rskRowNone (ho.symm.trans h)).2] at he
    obtain ⟨hrs,hxz⟩ := List.append_inj' he rfl
    exact ⟨(List.cons.inj hxz).1,hrs⟩
  | some y =>
    obtain ⟨a,b,hr',he',ha,hb⟩ := rskBumpCut hr h
    obtain ⟨c,d,hs',hf',hc,hd⟩ := rskBumpCut hs (ho.symm.trans h)
    rw [he',hf'] at he
    obtain ⟨hac,hbd⟩ := rskCutUnique ha hb hc hd he
    obtain ⟨heq,hxz⟩ := List.append_inj' hac rfl
    exact ⟨(List.cons.inj hxz).1,by rw [hr',hs',heq,hbd]⟩

end TrimmedKeyl487
