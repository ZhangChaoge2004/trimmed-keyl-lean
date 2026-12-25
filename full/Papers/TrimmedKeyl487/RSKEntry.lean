import Papers.TrimmedKeyl487.RSKImageLines

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

def rskEntry (t : RSKImage a) (i : Fin d) (b : Fin (rows a i)) : Fin d :=
  (rskLine t.val i.val)[b.val]'(by rw [rskImageLineLength]; exact b.isLt)

theorem rskEntryList (t : RSKImage a) (i : Fin d) :
    ofFn (rskEntry t i) = rskLine t.val i.val := by
  apply List.ext_getElem
  · rw [length_ofFn,rskImageLineLength]
  · intro j h k
    rw [List.getElem_ofFn]
    rfl

theorem rskEntryMono (t : RSKImage a) (i : Fin d) : Monotone (rskEntry t i) := by
  intro b c h
  rcases h.eq_or_lt with he|hlt
  · exact le_of_eq (congrArg (rskEntry t i) he)
  · have hb : b.val < (rskLine t.val i.val).length := by rw [rskImageLineLength]; exact b.isLt
    have hc : c.val < (rskLine t.val i.val).length := by rw [rskImageLineLength]; exact c.isLt
    exact List.pairwise_iff_getElem.mp (rskLineOrder (rskImageOrdered t) i.val) _ _ hb hc hlt

theorem rskEntryExt {t u : RSKImage a} (he : ∀ i, rskEntry t i = rskEntry u i) : t = u := by
  apply rskImageExt
  intro i
  rw [← rskEntryList,← rskEntryList,he i]

end TrimmedKeyl487
