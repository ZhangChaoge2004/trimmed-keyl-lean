import Papers.TrimmedKeyl487.RSKRowTime

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

theorem rskInsertTime {x : α ×ₗ ℕ} {t : List (List (α ×ₗ ℕ))}
    (ho : rskOrdered t) (ht : (rskWord t ++ [x]).Pairwise rskEarlier) :
    (rskWord (rskInsert x t)).Pairwise rskEarlier := by
  induction t generalizing x with
  | nil => exact ht
  | cons r t ih =>
    obtain ⟨hr,ho⟩ := forall_mem_cons.mp ho
    rw [rskWord,append_assoc,pairwise_append] at ht
    have hm : (rskWord t ++ (rskRow x r).1.toList ++ (rskRow x r).2).Pairwise rskEarlier := by
      rw [append_assoc,pairwise_append]
      exact ⟨ht.1,rskRowTime hr ht.2.1,fun a ha b hb =>
        ht.2.2 a ha b ((rskRowPerm x r).mem_iff.mpr hb)⟩
    rw [rskInsert,rskWord]
    cases hy : (rskRow x r).1 with
    | none =>
      simp only [hy,Option.toList_none,append_nil] at hm
      exact hm
    | some y =>
      simp only [hy,Option.toList_some,pairwise_append] at hm
      refine pairwise_append.mpr ⟨ih ho ?_,hm.2.1,?_⟩
      · exact pairwise_append.mpr hm.1
      · exact fun a ha => hm.2.2 a ((rskInsertPerm y t).mem_iff.mpr ha)

end TrimmedKeyl487
