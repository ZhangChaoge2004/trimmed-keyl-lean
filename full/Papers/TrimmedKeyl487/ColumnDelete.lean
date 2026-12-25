import Papers.TrimmedKeyl487.Polytabloid
import Mathlib.Data.Finset.Powerset

open QIT QIT.TensorPower
namespace TrimmedKeyl487
noncomputable section
variable {d n m h : ℕ}

def columnHeight (u : Fin d → ℕ) := (Finset.univ.filter (fun i => 0 < u i)).card
def afterColumn (u : Fin d → ℕ) (i : Fin d) := u i - 1

theorem columnSize (u : Fin d → ℕ) :
    columnHeight u + ∑ i, afterColumn u i = ∑ i, u i := by
  have hc : columnHeight u = ∑ i, if 0 < u i then 1 else 0 := by simp [columnHeight]
  rw [hc,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold afterColumn; split <;> omega

theorem columnPositive {u : Fin d → ℕ} (hu : Antitone u) (i : Fin d) :
    i.val < columnHeight u ↔ 0 < u i :=
  initialCount (fun j => 0 < u j) (fun _ _ hij hj => lt_of_lt_of_le hj (hu hij)) i

theorem columnRestore {u : Fin d → ℕ} (hu : Antitone u) (i : Fin d) :
    (if i.val < columnHeight u then 1 else 0) + afterColumn u i = u i := by
  simp only [columnPositive hu]
  unfold afterColumn
  split <;> omega

theorem columnLe (a : Diagram d n) : columnHeight (rows a) ≤ n := by
  have he := columnSize (rows a)
  rw [rowsSize] at he
  omega

theorem columnDimension (u : Fin d → ℕ) : columnHeight u ≤ d :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

def deleteColumn (a : Diagram d n) (hh : columnHeight (rows a) = h) : Diagram d (n-h) :=
  ⟨afterColumn (rows a),fun _ _ hij => Nat.sub_le_sub_right (rowsAntitone a hij) 1,by
    have he := columnSize (rows a)
    rw [rowsSize,hh] at he
    omega⟩

theorem deleteColumnInj {a b : Diagram d n} (ha : columnHeight (rows a) = h)
    (hb : columnHeight (rows b) = h) (he : deleteColumn a ha = deleteColumn b hb) : a = b := by
  have hu : afterColumn (rows a) = afterColumn (rows b) := congrArg rows he
  apply rowsInjective
  funext i
  rw [← columnRestore (rowsAntitone a) i,← columnRestore (rowsAntitone b) i,ha,hb,hu]

def rowList : (n : ℕ) → Word d n → List (Fin d)
  | 0, _ => []
  | n+1, w => w.1 :: rowList n w.2

def firstMask : (n : ℕ) → Word d n → Finset ℕ
  | 0, _ => ∅
  | n+1, w => if weight n w.2 w.1 = 0 then insert n (firstMask n w.2) else firstMask n w.2

def remainingRows : (n : ℕ) → Word d n → List (Fin d)
  | 0, _ => []
  | n+1, w => if weight n w.2 w.1 = 0 then remainingRows n w.2 else w.1 :: remainingRows n w.2

theorem firstMaskRange : ∀ n (w : Word d n), firstMask n w ⊆ Finset.range n
  | 0, _ => by simp [firstMask]
  | n+1, w => by
    rw [firstMask,Finset.range_add_one]
    split
    · exact Finset.insert_subset_insert n (firstMaskRange n w.2)
    · exact (firstMaskRange n w.2).trans (Finset.subset_insert _ _)

theorem maskLast (w : Word d (n+1)) :
    n ∈ firstMask (n+1) w ↔ weight n w.2 w.1 = 0 := by
  have hn : n ∉ firstMask n w.2 := fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (firstMaskRange _ _ h))
  rw [firstMask]
  split <;> simp_all

theorem maskPrior (w : Word d (n+1)) : (firstMask (n+1) w).erase n = firstMask n w.2 := by
  have hn : n ∉ firstMask n w.2 := fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (firstMaskRange _ _ h))
  rw [firstMask]
  split <;> simp [hn]

theorem columnWord : ∀ n (w : Word d n), StandardPath n w →
    (firstMask n w).card = columnHeight (weight n w) ∧
    ∃ (k : ℕ) (v : Word d k), rowList k v = remainingRows n w ∧
      weight k v = afterColumn (weight n w) ∧ StandardPath k v
  | 0, _, _ => by
    refine ⟨by simp [firstMask,columnHeight,weight],0,PUnit.unit,rfl,?_,trivial⟩
    funext i
    rfl
  | n+1, w, hw => by
    obtain ⟨hs,ht⟩ := hw
    obtain ⟨hc,k,v,hl,hv,hp⟩ := columnWord n w.2 ht
    have hne : n ∉ firstMask n w.2 := fun h => (Nat.lt_irrefl _) (Finset.mem_range.mp (firstMaskRange _ _ h))
    have hm := columnSize (weight (n+1) w)
    rw [weightSum] at hm
    have hk := columnSize (weight n w.2)
    rw [weightSum,← hv,weightSum] at hk
    by_cases hz : weight n w.2 w.1 = 0
    · have he : weight k v = afterColumn (weight (n+1) w) := by
        rw [hv]
        funext i
        simp only [afterColumn,weight]
        split
        · rename_i hi
          rw [hi,hz]
        · simp
      rw [← he,weightSum] at hm
      refine ⟨by rw [firstMask,ite_eq_left hz,Finset.card_insert_of_notMem hne];omega,k,v,?_,he,hp⟩
      rw [remainingRows,ite_eq_left hz,hl]
    · have he : weight (k+1) (w.1,v) = afterColumn (weight (n+1) w) := by
        funext i
        simp only [weight,hv,afterColumn]
        split
        · rename_i hi
          rw [hi]
          omega
        · simp
      rw [← he,weightSum (ι:=Fin d) (k+1) (w.1,v)] at hm
      refine ⟨by rw [firstMask,ite_eq_right hz];omega,k+1,(w.1,v),?_,he,?_,hp⟩
      · rw [remainingRows,ite_eq_right hz,← hl]
        rfl
      · rw [he]
        exact fun _ _ hij => Nat.sub_le_sub_right (hs hij) 1

end
end TrimmedKeyl487
