import Papers.TrimmedKeyl487.RSKGreene

namespace TrimmedKeyl487
open List Function
variable {α ι : Type} [LinearOrder α] [LinearOrder ι] {k m : ℕ}
variable {s : Fin k → WithTop α} {u : List ι} {f : ι → α}
variable {S : Fin k → Finset ι} {a b : ι} {i j : Fin k}

structure RSKFamily (f : ι → α) (s : Fin k → WithTop α) (u : List ι)
    (S : Fin k → Finset ι) : Prop where
  mem : ∀ i, ∀ a ∈ S i, a ∈ u
  below : ∀ i, ∀ a ∈ S i, (f a : WithTop α) < s i
  desc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a < b → f b < f a
  unique : ∀ i j a, a ∈ S i → a ∈ S j → i = j

def rskSize (S : Fin k → Finset ι) := ∑ i, (S i).card

def rskAdd (a : ι) (i : Fin k) (S : Fin k → Finset ι) :=
  update S i (insert a (S i))

theorem rskAddMem : b ∈ rskAdd a i S j ↔ (j = i ∧ b = a) ∨ b ∈ S j := by
  by_cases h : j = i <;> simp [rskAdd,h]

theorem rskAddSize (ha : a ∉ S i) : rskSize (rskAdd a i S) = rskSize S + 1 := by
  have he (j : Fin k) : (rskAdd a i S j).card = (S j).card + if j = i then 1 else 0 := by
    by_cases h : j = i <;> simp [rskAdd,h,ha]
  simp only [rskSize,he,Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (f:=fun x => if x = i then (1:ℕ) else 0)
    (fun _ _ hn => by simp [hn]) (by simp)]
  simp

end TrimmedKeyl487
