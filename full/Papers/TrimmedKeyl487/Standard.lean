import Papers.TrimmedKeyl487.Resolution

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

def wordNumber : (n : ℕ) → Word d n → ℕ
  | 0, _ => 0
  | n+1, w => w.1.val * d^n + wordNumber n w.2

theorem wordNumberLt : ∀ n (w : Word d n), wordNumber n w < d^n
  | 0, _ => by simp [wordNumber]
  | n+1, ⟨i,u⟩ => by
    rw [pow_succ']
    change i.val * d^n + wordNumber n u < _
    have h := Nat.mul_le_mul_right (d^n) i.isLt
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left (wordNumberLt n u) _).trans_le h

theorem wordNumberStep {i j : Fin d} (u v : Word d n) (h : i < j) :
    wordNumber (d := d) (n+1) (i,u) < wordNumber (d := d) (n+1) (j,v) := by
  have ht := Nat.mul_le_mul_right (d^n) (show i.val + 1 ≤ j.val from h)
  rw [Nat.succ_mul] at ht
  have hu := wordNumberLt n u
  simp only [wordNumber]
  omega

theorem wordNumberInj : ∀ n, Function.Injective (wordNumber (d := d) n)
  | 0 => by rintro ⟨⟩ ⟨⟩ _; rfl
  | n+1 => by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    rcases lt_trichotomy i j with h | h | h
    · exact ((wordNumberStep u v h).ne he).elim
    · subst j
      simp only [wordNumber, Nat.add_right_inj] at he
      exact congrArg (fun t => (i,t)) (wordNumberInj n he)
    · exact ((wordNumberStep v u h).ne he.symm).elim

def Leading (x : Word d n → ℂ) (w : Word d n) : Prop :=
  x w ≠ 0 ∧ ∀ a, x a ≠ 0 → wordNumber n a ≤ wordNumber n w

theorem leadingExists {x : Word d n → ℂ} (hx : x ≠ 0) : ∃ w, Leading x w := by
  classical
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hx
  let s := Finset.univ.filter (fun a => x a ≠ 0)
  have hs : s.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw⟩⟩
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s (wordNumber n) hs
  exact ⟨a,(Finset.mem_filter.mp ha).2,fun b hb => hm b (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb⟩)⟩

def sliceAt (x : Word d (n+1) → ℂ) (i : Fin d) (u : Word d n) := x (i,u)

theorem genUnitSlice (a b i : Fin d) (x : Word d (n+1) → ℂ) (u : Word d n) :
    (genUnit (n+1) a b *ᵥ x) (i,u) =
      (if a = i then x (b,u) else 0) + (genUnit n a b *ᵥ sliceAt x i) u := by
  let z : Fin d × Word d n → ℂ := x
  change ((single a b (1 : ℂ) ⊗ₖ (1 : CMatrix (Word d n)) +
    (1 : CMatrix (Fin d)) ⊗ₖ genUnit n a b) *ᵥ z) (i,u) = _
  rw [add_mulVec, Pi.add_apply]
  congr 1
  · by_cases ha : a = i <;>
      simp [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,ha,Matrix.one_apply,
        single_apply,ite_mul]
    rfl
  · simp [mulVec,dotProduct,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
      ite_mul, sliceAt]
    rfl

theorem leadingTail {x : Word d (n+1) → ℂ} {i : Fin d} {u : Word d n}
    (h : Leading x (i,u)) : Leading (sliceAt x i) u := by
  refine ⟨h.1,?_⟩
  intro v hv
  have he := h.2 (i,v) hv
  simpa only [wordNumber,Nat.add_le_add_iff_left] using he

theorem highestTail {lam : Fin d → ℕ} {x : Word d (n+1) → ℂ} {i : Fin d} {u : Word d n}
    (hx : Highest lam x) (h : Leading x (i,u)) : Highest (weight n u) (sliceAt x i) := by
  constructor
  · apply weightSupport.mpr
    intro v hv
    have he := (weightSupport.mp hx.1 (i,v) hv).trans (weightSupport.mp hx.1 (i,u) h.1).symm
    funext j
    exact Nat.add_left_cancel (congrFun he j)
  · intro a b hab
    funext v
    have he := congrFun (hx.2 a b hab) (i,v)
    rw [genUnitSlice] at he
    have hz : (if a = i then x (b,v) else 0) = 0 := by
      split
      next ha =>
        subst a
        by_contra hn
        exact (wordNumberStep u v hab).not_ge (h.2 (b,v) hn)
      next => rfl
    rw [hz,zero_add] at he
    exact he

/-- 从最大格逆序删除时的行号序列，所有后缀均给出分拆。 -/
def StandardPath : (n : ℕ) → Word d n → Prop
  | 0, _ => True
  | n+1, w => Antitone (weight (n+1) w) ∧ StandardPath n w.2

theorem leadingStandard : ∀ {n} {lam : Fin d → ℕ} {x : Word d n → ℂ} {w : Word d n},
    Highest lam x → Leading x w → StandardPath n w
  | 0, _, _, _, _, _ => trivial
  | n+1, lam, x, ⟨i,u⟩, hx, hw => by
    have hn : x ≠ 0 := fun h => hw.1 (congrFun h _)
    change Antitone (weight (n+1) (i,u)) ∧ StandardPath n u
    rw [weightSupport.mp hx.1 _ hw.1]
    exact ⟨highestAntitone hn hx, leadingStandard (highestTail hx hw) (leadingTail hw)⟩

def StandardTableau (a : Diagram d n) :=
  {w : Word d n // weight n w = rows a ∧ StandardPath n w}

instance (a : Diagram d n) : Fintype (StandardTableau a) :=
  Fintype.ofInjective (fun w : StandardTableau a => w.val) (fun _ _ h => Subtype.ext h)

def restrictStandard (a : Diagram d n) :
    (Word d n → ℂ) →ₗ[ℂ] (StandardTableau a → ℂ) where
  toFun x w := x w.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem standardDetermines (a : Diagram d n) {x : Word d n → ℂ}
    (hx : Highest (rows a) x) (hz : restrictStandard a x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨w,hw⟩ := leadingExists hn
  let v : StandardTableau a := ⟨w,weightSupport.mp hx.1 _ hw.1,leadingStandard hx hw⟩
  exact hw.1 (congrFun hz v)

def standardMap (a : Diagram d n) :
    (euclideanPart (highestSpace n (rows a))) →ₗ[ℂ] (StandardTableau a → ℂ) :=
  (restrictStandard a).comp
    ((WithLp.linearEquiv 2 ℂ (Word d n → ℂ)).toLinearMap.comp
      (euclideanPart (highestSpace n (rows a))).subtype)

theorem standardMapInj (a : Diagram d n) : Function.Injective (standardMap a) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply (WithLp.linearEquiv 2 ℂ (Word d n → ℂ)).injective
  exact standardDetermines a (x := x.val.ofLp) x.property hx

theorem multiplicityUpper (a : Diagram d n) : multiplicity a ≤ Fintype.card (StandardTableau a) := by
  have h := LinearMap.finrank_le_finrank_of_injective (standardMapInj a)
  rw [Module.finrank_pi] at h
  exact h

end
end TrimmedKeyl487
