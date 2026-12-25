import Papers.TrimmedKeyl487.Orbit
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Embedding

open QIT QIT.TensorPower Matrix
open scoped Kronecker

namespace TrimmedKeyl487
noncomputable section

private theorem restrictLeadingSum {d h : ℕ} (hd : h ≤ d) (p : Fin d → ℂ)
    (hz : ∀ k : Fin d, h ≤ k.val → p k = 0) :
    ∑ k, p k = ∑ i : Fin h, p (Fin.castLE hd i) := by
  classical
  let e := Fin.castLEEmb hd
  have hs : ∑ k ∈ Finset.univ.map e, p k = ∑ k, p k := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    apply hz
    by_contra! hlt
    exact hk (Finset.mem_map.mpr ⟨⟨k.val,hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  simpa [e, Fin.castLEEmb] using hs.symm

/-- upper.tex 69–72，一列的实际行列式对上三角因子的变换律。 -/
theorem triangularColumnMinor {d h : ℕ} (hd : h ≤ d) (U R : CMatrix (Fin d))
    (hR : R.IsUpperTriangular) (I : Fin h → Fin d) :
    columnMinor hd (U*R) I =
      columnMinor hd U I * ∏ j : Fin h, R (Fin.castLE hd j) (Fin.castLE hd j) := by
  let e := Fin.castLE hd
  have hm : (U*R).submatrix I e = U.submatrix I e * R.submatrix e e := by
    ext i j
    change (∑ k, U (I i) k * R k (e j)) = ∑ k, U (I i) (e k) * R (e k) (e j)
    apply restrictLeadingSum hd
    intro k hk
    have hj : e j < k := show j.val < k.val from lt_of_lt_of_le j.isLt hk
    exact mul_eq_zero.mpr (Or.inr (show R k (e j) = 0 from @hR k (e j) hj))
  have ht : (R.submatrix e e).IsUpperTriangular := by
    intro i j hij
    exact hR (show e j < e i from hij)
  change ((U*R).submatrix I e).det = _
  rw [hm, Matrix.det_mul, Matrix.det_of_isUpperTriangular ht]
  rfl


private theorem leadingProduct {d h : ℕ} (hd : h ≤ d) (p : Fin d → ℂ) :
    (∏ j : Fin h, p (Fin.castLE hd j)) =
      ∏ i : Fin d, if i.val < h then p i else 1 := by
  classical
  let e := Fin.castLEEmb hd
  have hsets : Finset.univ.map e = Finset.univ.filter (fun i : Fin d => i.val < h) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨j,rfl⟩
      exact j.isLt
    · intro hi
      exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
  rw [← Finset.prod_filter, ← hsets, Finset.prod_map]
  rfl

/-- 多列外幂旗标的实际最高权字符，行指数由列高计算。 -/
theorem triangularFlagAmplitude {d n : ℕ} (height : Fin n → Fin (d+1)) (U R : CMatrix (Fin d))
    (hR : R.IsUpperTriangular) (I : (b : Fin n) → Fin (height b).val → Fin d) :
    flagAmplitude height (U*R) I =
      flagAmplitude height U I * ∏ i : Fin d, R i i ^ rowSize height i := by
  classical
  simp only [flagAmplitude, triangularColumnMinor _ U R hR, Finset.prod_mul_distrib]
  congr 1
  simp_rw [leadingProduct (p := fun i => R i i)]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter, Finset.prod_const]
  rfl

variable {d n k : ℕ}

theorem tensorEntryDeriv (X : CMatrix (Fin d)) : ∀ n (x y : Word d n),
    HasDerivAt (fun t : ℂ => tensorPowMatrix (1 + t • X) n x y) (copyGenerator X n x y) 0
  | 0, x, y => by
    change HasDerivAt (fun _ : ℂ => (1 : CMatrix (Word d 0)) x y) 0 0
    exact hasDerivAt_const _ _
  | n+1, ⟨i,x⟩, ⟨j,y⟩ => by
    have hl : HasDerivAt (fun t : ℂ => (1 + t • X) i j) (X i j) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).mul_const (X i j)).const_add ((1 : CMatrix (Fin d)) i j))
    have ht := hl.mul (tensorEntryDeriv X n x y)
    simp only [zero_smul,add_zero,tensorPowMatrix_one] at ht
    exact ht

theorem tensorActionDeriv (X : CMatrix (Fin d)) (v : Word d n → ℂ) (x : Word d n) :
    HasDerivAt (fun t : ℂ => (tensorPowMatrix (1 + t • X) n *ᵥ v) x)
      ((copyGenerator X n *ᵥ v) x) 0 := by
  simp only [mulVec,dotProduct]
  exact HasDerivAt.fun_sum (fun y _ => (tensorEntryDeriv X n x y).mul_const (v y))

theorem triangularWord (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (R : CMatrix (Fin d)) (hr : R.IsUpperTriangular) :
    tensorPowMatrix R n *ᵥ wordFlag h e 1 =
      (∏ i, R i i ^ rowSize h i) • wordFlag h e 1 := by
  rw [wordFlagAction, Matrix.mul_one]
  funext w
  have he := triangularFlagAmplitude h 1 R hr (flagEquiv h e w)
  rw [Matrix.one_mul, mul_comm] at he
  exact he

theorem upperLine (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (i j : Fin d) (hij : i ≤ j) (t : ℂ) :
    tensorPowMatrix (1 + t • single i j (1 : ℂ)) n *ᵥ wordFlag h e 1 =
      (if i = j then (1+t) ^ rowSize h i else 1) • wordFlag h e 1 := by
  have ht : (1 + t • single i j (1 : ℂ) : CMatrix (Fin d)).IsUpperTriangular := by
    intro a b hba
    change b < a at hba
    have hn : ¬(i = a ∧ j = b) := by rintro ⟨rfl,rfl⟩; exact hba.not_ge hij
    simp [hba.ne',hn]
  rw [triangularWord h e _ ht]
  congr 1
  by_cases he : i = j
  · subst j
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp
  · rw [ite_eq_right he]
    apply Finset.prod_eq_one
    intro b _
    have hn : ¬ (i = b ∧ j = b) := fun h => he (h.1.trans h.2.symm)
    simp [hn]

theorem wordFlagHighest (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    Highest (rowSize h) (wordFlag h e 1) := by
  constructor
  · intro i
    funext w
    have ht := tensorActionDeriv (single i i 1) (wordFlag h e 1) w
    simp only [upperLine h e i i le_rfl, ite_true, Pi.smul_apply, smul_eq_mul] at ht
    have hs := (((hasDerivAt_id' (0 : ℂ)).const_add 1).pow (rowSize h i)).mul_const
      (wordFlag h e 1 w)
    simpa [genUnit] using ht.unique hs
  · intro i j hij
    funext w
    have ht := tensorActionDeriv (single i j 1) (wordFlag h e 1) w
    simp only [upperLine h e i j hij.le, ite_eq_right hij.ne, one_smul] at ht
    exact ht.unique (hasDerivAt_const _ _)

theorem columnIrreducible (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    orbit (wordFlag h e 1) ≠ ⊥ ∧
      ∀ L : Submodule ℂ (Word d n → ℂ), UnitaryInvariant L → L ≤ orbit (wordFlag h e 1) →
        L ≠ ⊥ → L = orbit (wordFlag h e 1) :=
  ⟨orbitNonzero (wordFlagNonzero h e), fun _ hi hl hn =>
    orbitIrreducible (wordFlagHighest h e) hi hl hn⟩

end
end TrimmedKeyl487
