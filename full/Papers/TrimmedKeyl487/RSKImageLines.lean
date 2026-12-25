import Papers.TrimmedKeyl487.RSKLineExt

namespace TrimmedKeyl487
open List
open scoped Classical
variable {d n : ℕ} {a : Diagram d n}

theorem rskImageColumns (t : RSKImage a) : rskColumns t.val := by
  obtain ⟨w,he⟩ := t.property
  rw [← he]
  exact rskTableColumns _

theorem rskImageOrdered (t : RSKImage a) : rskOrdered t.val := by
  obtain ⟨w,he⟩ := t.property
  rw [← he]
  exact rskTableOrder _

theorem rskImageLength (t : RSKImage a) : t.val.length ≤ d := by
  rw [← rskHeightZero (rskImageColumns t)]
  obtain ⟨w,he⟩ := t.property
  rw [← he]
  exact rskHeightBound w.val 0

theorem rskImageLineLength (t : RSKImage a) (i : Fin d) :
    (rskLine t.val i.val).length = rows a i := by
  obtain ⟨w,he⟩ := t.property
  rw [← he,rskOutput,rskLineLength,← rskDiagramWidth,w.property]

theorem rskImageExt {t u : RSKImage a}
    (h : ∀ i : Fin d, rskLine t.val i.val = rskLine u.val i.val) : t = u :=
  Subtype.ext (rskLineExt (rskNonemptyRows (rskImageColumns t))
    (rskNonemptyRows (rskImageColumns u)) (rskImageLength t) (rskImageLength u) h)

end TrimmedKeyl487
