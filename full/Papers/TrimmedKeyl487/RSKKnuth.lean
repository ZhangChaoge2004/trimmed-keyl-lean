import Papers.TrimmedKeyl487.RSKTableColumns

namespace TrimmedKeyl487
open List
variable {α : Type} [LinearOrder α]

inductive RSKKnuth : List α → List α → Prop
  | refl (w) : RSKKnuth w w
  | one {x y z : α} (hxy : x ≤ y) (hyz : y < z) : RSKKnuth [x,z,y] [z,x,y]
  | two {x y z : α} (hxy : x < y) (hyz : y ≤ z) : RSKKnuth [y,z,x] [y,x,z]
  | left (p) {u v} (h : RSKKnuth u v) : RSKKnuth (p ++ u) (p ++ v)
  | right (q) {u v} (h : RSKKnuth u v) : RSKKnuth (u ++ q) (v ++ q)
  | symm {u v} (h : RSKKnuth u v) : RSKKnuth v u
  | trans {u v w} (h : RSKKnuth u v) (g : RSKKnuth v w) : RSKKnuth u w

theorem rskMoveRight {x y : α} {q : List α}
    (hxy : x < y) (ho : (y :: q).Pairwise (· ≤ ·)) :
    RSKKnuth ((y :: q) ++ [x]) (y :: x :: q) := by
  induction q generalizing y with
  | nil => exact .refl _
  | cons z q ih =>
    obtain ⟨hy,hq⟩ := pairwise_cons.mp ho
    have hyz := hy z (by simp)
    have he := ih (lt_of_lt_of_le hxy hyz) hq
    exact (RSKKnuth.left [y] he).trans (RSKKnuth.right q (.two hxy hyz))

end TrimmedKeyl487
