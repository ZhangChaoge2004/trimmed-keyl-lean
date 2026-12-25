import Papers.TrimmedKeyl487.LabelMass

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n b : ℕ}

def enlargeWord (h : b ≤ d) : (n : ℕ) → Word b n → Word d n
  | 0, _ => PUnit.unit
  | n+1, w => (Fin.castLE h w.1, enlargeWord h n w.2)

theorem enlargeInjective (h : b ≤ d) : ∀ n, Function.Injective (enlargeWord h n)
  | 0 => by rintro ⟨⟩ ⟨⟩ _; rfl
  | n+1 => by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    change (Fin.castLE h i,enlargeWord h n u) = (Fin.castLE h j,enlargeWord h n v) at he
    obtain ⟨hij,huv⟩ := Prod.mk.inj he
    rw [Fin.castLE_inj] at hij
    obtain rfl := hij
    obtain rfl := enlargeInjective h n huv
    rfl

theorem enlargeWeight (h : b ≤ d) : ∀ n (w : Word b n) (i : Fin b),
    weight n (enlargeWord h n w) (Fin.castLE h i) = weight n w i
  | 0, _, _ => rfl
  | n+1, ⟨j,w⟩, i => by simp only [weight,enlargeWord,Fin.castLE_inj,enlargeWeight h n]

theorem enlargeZero (h : b ≤ d) : ∀ n (w : Word b n) (i : Fin d), b ≤ i.val →
    weight n (enlargeWord h n w) i = 0
  | 0, _, _, _ => rfl
  | n+1, ⟨j,w⟩, i, hi => by
    have hn : i ≠ Fin.castLE h j := fun he => (not_lt_of_ge hi) (he ▸ j.isLt)
    simp [weight,enlargeWord,hn,enlargeZero h n w i hi]

theorem enlargeRange (h : b ≤ d) : ∀ n (w : Word d n),
    (∀ i : Fin d, b ≤ i.val → weight n w i = 0) → ∃ u, enlargeWord h n u = w
  | 0, ⟨⟩, _ => ⟨PUnit.unit,rfl⟩
  | n+1, ⟨j,w⟩, hw => by
    have hj : j.val < b := by
      by_contra! he
      have hn := hw j he
      simp [weight] at hn
    obtain ⟨u,rfl⟩ := enlargeRange h n w (by
      intro i hi
      have ht := hw i hi
      simp only [weight,Nat.add_eq_zero_iff] at ht
      exact ht.2)
    exact ⟨(⟨j.val,hj⟩,u),rfl⟩

theorem enlargeOrder (h : b ≤ d) (w : Word b n) :
    Antitone (weight n (enlargeWord h n w)) ↔ Antitone (weight n w) := by
  constructor
  · intro hs i j hij
    simpa only [enlargeWeight] using hs (show Fin.castLE h i ≤ Fin.castLE h j from hij)
  · intro hs i j hij
    by_cases hj : b ≤ j.val
    · rw [enlargeZero h n w j hj]
      exact Nat.zero_le _
    have hl : j.val < b := Nat.lt_of_not_ge hj
    let u : Fin b := ⟨i.val,lt_of_le_of_lt hij hl⟩
    let v : Fin b := ⟨j.val,hl⟩
    change weight n (enlargeWord h n w) (Fin.castLE h v) ≤
      weight n (enlargeWord h n w) (Fin.castLE h u)
    rw [enlargeWeight,enlargeWeight]
    exact hs (show u ≤ v from hij)

theorem enlargePath (h : b ≤ d) : ∀ n (w : Word b n),
    StandardPath n (enlargeWord h n w) ↔ StandardPath n w
  | 0, _ => Iff.rfl
  | n+1, ⟨i,u⟩ => by
    exact and_congr (enlargeOrder (n := n+1) h (i,u)) (enlargePath h n u)

theorem projectedRow (a : Diagram d n) (h : b ≤ d) (hb : ∀ p, shapeGrid a p ≤ b)
    (i : Fin b) : rows a (Fin.castLE h i) = rows (projectedShape a hb) i := by
  rw [← heightsRows a]
  rfl

theorem distantRow (a : Diagram d n) (hb : ∀ p, shapeGrid a p ≤ b)
    (i : Fin d) (hi : b ≤ i.val) : rows a i = 0 := by
  rw [← heightsRows a,rowSize]
  have he : ∀ p, ¬i.val < (heights a p).val := fun p => not_lt_of_ge ((hb p).trans hi)
  simp [he]

theorem enlargeRows (a : Diagram d n) (h : b ≤ d) (hb : ∀ p, shapeGrid a p ≤ b)
    (w : Word b n) :
    weight n (enlargeWord h n w) = rows a ↔ weight n w = rows (projectedShape a hb) := by
  constructor
  · intro hw
    funext i
    rw [← projectedRow a h hb,← hw,enlargeWeight]
  · intro hw
    funext i
    by_cases hi : b ≤ i.val
    · rw [enlargeZero h n w i hi,distantRow a hb i hi]
    let u : Fin b := ⟨i.val,Nat.lt_of_not_ge hi⟩
    change weight n _ (Fin.castLE h u) = rows a (Fin.castLE h u)
    rw [enlargeWeight,hw,projectedRow a h hb]

def extendStandard (a : Diagram d n) (h : b ≤ d) (hb : ∀ p, shapeGrid a p ≤ b)
    (u : StandardTableau (projectedShape a hb)) : StandardTableau a :=
  ⟨enlargeWord h n u.val,(enlargeRows a h hb _).mpr u.property.1,
    (enlargePath h n _).mpr u.property.2⟩

theorem alphabetBijective (a : Diagram d n) (h : b ≤ d) (hb : ∀ p, shapeGrid a p ≤ b) :
    Function.Bijective (extendStandard a h hb) := by
  constructor
  · intro u v he
    exact Subtype.ext (enlargeInjective h n (congrArg Subtype.val he))
  · rintro ⟨w,hw,hs⟩
    obtain ⟨u,rfl⟩ := enlargeRange h n w (by rw [hw];exact distantRow a hb)
    exact ⟨⟨u,(enlargeRows a h hb _).mp hw,(enlargePath h n _).mp hs⟩,rfl⟩

theorem projectedMultiplicity (a : Diagram d n) (h : b ≤ d) (hb : ∀ p, shapeGrid a p ≤ b) :
    multiplicity (projectedShape a hb) = multiplicity a := by
  rw [multiplicityCount,multiplicityCount]
  exact Fintype.card_congr (Equiv.ofBijective _ (alphabetBijective a h hb))

end
end TrimmedKeyl487
