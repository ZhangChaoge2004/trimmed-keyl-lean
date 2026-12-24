import Papers.TrimmedKeyl487.Permutation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section

variable {d k n r : ℕ}

abbrev FlagIndices (h : Fin k → Fin (d+1)) :=
  (b : Fin k) → Fin (h b).val → Fin d

def columnMinor {l : ℕ} (hl : l ≤ d) (U : CMatrix (Fin d)) (I : Fin l → Fin d) : ℂ :=
  (U.submatrix I (Fin.castLE hl)).det

def flagAmplitude (h : Fin k → Fin (d+1)) (U : CMatrix (Fin d)) (I : FlagIndices h) : ℂ :=
  ∏ b, columnMinor (Nat.le_of_lt_succ (h b).isLt) U (I b)

def flagTensorAction (h : Fin k → Fin (d+1)) (A : CMatrix (Fin d)) :
    CMatrix (FlagIndices h) :=
  fun I J => ∏ b, ∏ j, A (I b j) (J b j)

/-- 两个坐标展开沿用初稿中按行展开的证明，在当前类型上重新检查。 -/
theorem columnTensorAction {d h : ℕ} (hd : h ≤ d) (A U : CMatrix (Fin d)) (I : Fin h → Fin d) :
    columnMinor hd (A*U) I = ∑ J : Fin h → Fin d,
      (∏ j, A (I j) (J j))*columnMinor hd U J := by
  classical
  let e := Fin.castLE hd
  let r := fun (k : Fin d) (j : Fin h) => U k (e j)
  let L := (Matrix.detRowAlternating (n:=Fin h) (R:=ℂ)).toMultilinearMap
  have hmat : (A*U).submatrix I e = fun i => ∑ k, A (I i) k • r k := by
    ext i j; simp [Matrix.mul_apply,r,Finset.sum_apply]
  change L ((A*U).submatrix I e) = _
  rw [hmat,L.map_sum]
  apply Finset.sum_congr rfl
  intro J _
  rw [L.map_smul_univ]
  rfl

/-- 任意有限列高及任意环境矩阵都满足 R(A)v(U)=v(AU)。 -/
theorem tensorActionOnFlag {d n : ℕ} (height : Fin n → Fin (d+1)) (A U : CMatrix (Fin d)) :
    (flagTensorAction height A).mulVec (flagAmplitude height U) = flagAmplitude height (A*U) := by
  classical
  funext I
  let r := fun (b : Fin n) (K : Fin (height b).val → Fin d) =>
    (∏ j, A (I b j) (K j))*columnMinor (Nat.le_of_lt_succ (height b).isLt) U K
  symm
  calc
    _ = ∏ b, ∑ K, r b K := Finset.prod_congr rfl (fun b _ => columnTensorAction _ A U (I b))
    _ = ∑ J : FlagIndices height, ∏ b, r b (J b) := Fintype.prod_sum r
    _ = _ := by
      change _ = ∑ J : FlagIndices height, flagTensorAction height A I J*flagAmplitude height U J
      apply Finset.sum_congr rfl
      intro J _
      simp only [r,Finset.prod_mul_distrib,flagTensorAction,flagAmplitude]

def flagSpan (h : Fin k → Fin (d+1)) : Submodule ℂ (FlagIndices h → ℂ) :=
  Submodule.span ℂ (Set.range (flagAmplitude h))

theorem flagUnitCoordinate (h : Fin k → Fin (d+1)) :
    flagAmplitude h 1 (fun b => Fin.castLE (Nat.le_of_lt_succ (h b).isLt)) = 1 := by
  apply Finset.prod_eq_one
  intro b _
  let e := Fin.castLE (Nat.le_of_lt_succ (h b).isLt)
  have he : (1 : CMatrix (Fin d)).submatrix e e = 1 := by
    ext i j
    simp only [submatrix_apply, one_apply, e, Fin.castLE_inj]
  change ((1 : CMatrix (Fin d)).submatrix e e).det = 1
  rw [he, det_one]

theorem flagNonzero (h : Fin k → Fin (d+1)) : flagAmplitude h 1 ≠ 0 := by
  intro hz
  have hv := flagUnitCoordinate h
  rw [hz] at hv
  exact zero_ne_one hv

theorem columnMinorZero {l : ℕ} (hl : l ≤ d) (ρ U : CMatrix (Fin d))
    (h : ρ.rank < l) (I : Fin l → Fin d) : columnMinor hl (ρ * U) I = 0 := by
  by_contra ne
  have hr := (rank_submatrix_le (ρ * U) I (Fin.castLE hl)).trans (rank_mul_le_left ρ U)
  unfold columnMinor at ne
  rw [rank_of_det_ne_zero ne, Fintype.card_fin] at hr
  exact h.not_ge hr

theorem tallFlagZero (h : Fin k → Fin (d+1)) (ρ U : CMatrix (Fin d))
    (b : Fin k) (ht : ρ.rank < (h b).val) :
    (flagTensorAction h ρ).mulVec (flagAmplitude h U) = 0 := by
  rw [tensorActionOnFlag]
  funext I
  exact Finset.prod_eq_zero (Finset.mem_univ b) (columnMinorZero _ ρ U ht (I b))

theorem tallSpanZero (h : Fin k → Fin (d+1)) (ρ : CMatrix (Fin d))
    (b : Fin k) (ht : ρ.rank < (h b).val) :
    flagSpan h ≤ LinearMap.ker (flagTensorAction h ρ).mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨U,rfl⟩
  exact LinearMap.mem_ker.mpr (tallFlagZero h ρ U b ht)

theorem tallCompressionZero {κ : Type} (h : Fin k → Fin (d+1)) (ρ : CMatrix (Fin d))
    (b : Fin k) (ht : ρ.rank < (h b).val) (B : Matrix (FlagIndices h) κ ℂ)
    (hb : ∀ j, B.col j ∈ flagSpan h) : Bᴴ * flagTensorAction h ρ * B = 0 := by
  have hz : flagTensorAction h ρ * B = 0 := by
    ext i j
    have hm := LinearMap.mem_ker.mp (tallSpanZero h ρ b ht (hb j))
    exact congrFun hm i
  rw [Matrix.mul_assoc, hz, Matrix.mul_zero]

def rowSize (h : Fin k → Fin (d+1)) (i : Fin d) :=
  (Finset.univ.filter (fun b => i.val < (h b).val)).card

def rowCount (h : Fin k → Fin (d+1)) :=
  (Finset.univ.filter (fun i => 0 < rowSize h i)).card

theorem rowCountBound (h : Fin k → Fin (d+1)) (hr : ∀ b, (h b).val ≤ r) :
    rowCount h ≤ r := by
  rw [← Finset.card_range r]
  apply Finset.card_le_card_of_injOn Fin.val
  · intro i hi
    obtain ⟨b,hb⟩ := Finset.card_pos.mp (Finset.mem_filter.mp hi).2
    exact Finset.mem_range.mpr ((Finset.mem_filter.mp hb).2.trans_le (hr b))
  · exact Fin.val_injective.injOn

theorem nonzeroLabelHeights {κ : Type} [Fintype κ] (h : Fin k → Fin (d+1))
    (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r) (B : Matrix (FlagIndices h) κ ℂ)
    (hb : ∀ j, B.col j ∈ flagSpan h) (m : ℕ)
    (hp : (m : ℂ) * (Bᴴ * flagTensorAction h ρ * B).trace ≠ 0) :
    ∀ b, (h b).val ≤ r := by
  intro b
  by_contra! ht
  apply hp
  rw [tallCompressionZero h ρ b (lt_of_le_of_lt hr ht) B hb, trace_zero, mul_zero]

theorem nonzeroLabelRows {κ : Type} [Fintype κ] (h : Fin k → Fin (d+1))
    (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r) (B : Matrix (FlagIndices h) κ ℂ)
    (hb : ∀ j, B.col j ∈ flagSpan h) (m : ℕ)
    (hp : (m : ℂ) * (Bᴴ * flagTensorAction h ρ * B).trace ≠ 0) :
    rowCount h ≤ r := rowCountBound h (nonzeroLabelHeights h ρ hr B hb m hp)

/-- 把各列的槽编号实际对应到联合输入的张量槽。 -/
abbrev Slots (h : Fin k → Fin (d+1)) := Σ b, Fin (h b).val

def slotOrder (h : Fin k → Fin (d+1)) (hn : ∑ b, (h b).val = n) : Slots h ≃ Fin n :=
  Fintype.equivFinOfCardEq (by simp [Slots, hn])

def flagEquiv (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) :
    TensorPower (Fin d) n ≃ FlagIndices h where
  toFun x := fun b j => tensorPowerEquiv n x (e ⟨b,j⟩)
  invFun I := (tensorPowerEquiv n).symm (fun i => I (e.symm i).1 (e.symm i).2)
  left_inv x := by
    apply (tensorPowerEquiv n).injective
    funext i
    simp
  right_inv I := by
    funext b j
    simp
    exact congrArg (fun a : Slots h => I a.1 a.2) (e.symm_apply_apply ⟨b,j⟩)

theorem copiesByColumn (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n) (A : CMatrix (Fin d)) :
    tensorPowMatrix A n = (flagTensorAction h A).submatrix (flagEquiv h e) (flagEquiv h e) := by
  ext x y
  rw [copiesEntry, ← Equiv.prod_comp e, Fintype.prod_sigma]
  rfl

theorem copyFlagCompression {κ : Type} (h : Fin k → Fin (d+1)) (e : Slots h ≃ Fin n)
    (A : CMatrix (Fin d)) (B : Matrix (FlagIndices h) κ ℂ) :
    (B.submatrix (flagEquiv h e) id)ᴴ * tensorPowMatrix A n * B.submatrix (flagEquiv h e) id =
      Bᴴ * flagTensorAction h A * B := by
  rw [copiesByColumn h e, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

theorem physicalRankSupport {κ : Type} [Fintype κ] (h : Fin k → Fin (d+1))
    (e : Slots h ≃ Fin n) (ρ : CMatrix (Fin d)) (hr : ρ.rank ≤ r)
    (B : Matrix (FlagIndices h) κ ℂ) (hb : ∀ j, B.col j ∈ flagSpan h) (m : ℕ)
    (hp : (m : ℂ) * ((B.submatrix (flagEquiv h e) id)ᴴ * tensorPowMatrix ρ n *
      B.submatrix (flagEquiv h e) id).trace ≠ 0) : rowCount h ≤ r := by
  rw [copyFlagCompression] at hp
  exact nonzeroLabelRows h ρ hr B hb m hp

end
end TrimmedKeyl487
