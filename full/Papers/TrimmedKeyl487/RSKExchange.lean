import Papers.TrimmedKeyl487.RSKPacking

namespace TrimmedKeyl487
open List Function
variable {α : Type} [LinearOrder α] {k m : ℕ}
variable {s t : Fin k → WithTop α} {x y z : α} {w : List α}

theorem rskPackSwap {i j : Fin k} (hij : i ≠ j) (hyz : y ≤ z)
    (p : RSKPack (update (update s i x) j y) w m) :
    RSKPack (update (update s j x) i z) w m := by
  refine rskPackMono (Equiv.swap i j) (fun a => ?_) p
  by_cases hi : a = i
  · subst a; simp [hij,hij.symm]
  by_cases hj : a = j
  · subst a; simpa [hij,hij.symm] using hyz
  · simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

theorem rskPackExchange (p : RSKPack s (x :: y :: w) m)
    (same : ∀ (i : Fin k) (n : ℕ), (x : WithTop α) < s i → y < x →
      RSKPack (update s i y) w n → RSKPack s (y :: x :: w) (n+2)) :
    RSKPack s (y :: x :: w) m := by
  cases p with
  | skip _ p =>
    cases p with
    | skip _ p => exact .skip _ (.skip _ p)
    | take i h p => exact .take i h (.skip _ p)
  | take i hx p =>
    cases p with
    | skip _ p => exact .skip _ (.take i hx p)
    | take j hy p =>
      by_cases hij : i = j
      · subst j
        rw [update_self,WithTop.coe_lt_coe] at hy
        rw [update_idem] at p
        exact same i _ hx hy p
      · rw [update_of_ne (Ne.symm hij)] at hy
        rw [update_comm hij] at p
        exact .take j hy (.take i (by rw [update_of_ne hij]; exact hx) p)

end TrimmedKeyl487
