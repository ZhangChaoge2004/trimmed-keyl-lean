import Papers.TrimmedKeyl487.AllSwaps

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

theorem swapFirst (i : Fin d) (x : Word d n) (k : Fin n) :
    (permEquiv (n+1) (Equiv.swap 0 k.succ)⁻¹ (i,x)).1 = tensorPowerEquiv n x k := by
  have he := congrFun (tensorPowerEquiv_permEquiv (n+1) (Equiv.swap 0 k.succ)⁻¹
    (show Word d (n+1) from (i,x))) 0
  simp only [inv_inv,Equiv.swap_apply_left] at he
  exact he

theorem swapFixed (i : Fin d) (x : Word d n) (k : Fin n) (hi : i = tensorPowerEquiv n x k) :
    permEquiv (n+1) (Equiv.swap 0 k.succ)⁻¹ (i,x) = (i,x) := by
  apply (tensorPowerEquiv (n+1)).injective
  refine (tensorPowerEquiv_permEquiv (n+1) (Equiv.swap 0 k.succ)⁻¹
    (show Word d (n+1) from (i,x))).trans ?_
  rw [inv_inv]
  exact funext ((headSwapCondition i i x x k).mpr ⟨fun _ _ => rfl,hi,hi⟩)

theorem swappedEntry (A : CMatrix (Word d n)) (k : Fin n) (i : Fin d) (x : Word d n) :
    (frontSwap d k.succ * ((1 : CMatrix (Fin d)) ⊗ₖ A)) (i,x) (i,x) =
      if i = tensorPowerEquiv n x k then A x x else 0 := by
  let B := (1 : CMatrix (Fin d)) ⊗ₖ A
  let w : Word d (n+1) := (i,x)
  let y := permEquiv (n+1) (Equiv.swap 0 k.succ)⁻¹ w
  have he : (frontSwap d k.succ * B) (i,x) (i,x) = B y (i,x) :=
    congrFun (permutationMatrix_mulVec (n+1) (Equiv.swap 0 k.succ)⁻¹
      (show Word d (n+1) → ℂ from B.col (i,x))) w
  rw [he]
  by_cases hi : i = tensorPowerEquiv n x k
  · have hy : y = (i,x) := swapFixed i x k hi
    rw [hy,ite_eq_left hi]
    simp [B,kroneckerMap_apply]
  · have hn : y.1 ≠ i := (swapFirst i x k).trans_ne (Ne.symm hi)
    change (1 : CMatrix (Fin d)) y.1 i * A y.2 x = _
    rw [Matrix.one_apply_ne hn,zero_mul,ite_eq_right hi]

theorem frontTrace (A : CMatrix (Word d n)) (k : Fin n) :
    (frontSwap d k.succ * ((1 : CMatrix (Fin d)) ⊗ₖ A)).trace = A.trace := by
  rw [Matrix.trace,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.diag_apply,swappedEntry,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rfl

theorem frontTraceOne (d : ℕ) (k : Fin n) :
    (placeAction d (Equiv.swap (0 : Fin (n+1)) k.succ)).trace = (d : ℂ)^n := by
  have he := frontTrace (1 : CMatrix (Word d n)) k
  rw [one_kronecker_one,Matrix.mul_one,trace_one,QIT.tensorPower_card,Fintype.card_fin,
    Nat.cast_pow] at he
  exact he

theorem insertedTrace (d : ℕ) (p : Fin (n+1)) (σ : Equiv.Perm (Fin n)) :
    (placeAction d (Equiv.Perm.decomposeFin.symm (p,σ))).trace =
      (if p = 0 then (d : ℂ) else 1) * (placeAction d σ).trace := by
  cases p using Fin.cases with
  | zero =>
    change (placeAction d (tailPerm σ)).trace = _
    rw [tailPlace,ite_eq_left rfl]
    exact (trace_kronecker _ _).trans (by rw [trace_one,Fintype.card_fin])
  | succ k =>
    rw [insertPlace,ite_eq_right k.succ_ne_zero,one_mul]
    exact frontTrace _ k

theorem swapTraceMove (d : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (placeAction d (Equiv.swap i j)).trace = (placeAction d (Equiv.swap (σ i) (σ j))).trace := by
  have hm := congrArg (placeAction d) (Equiv.mul_swap_eq_swap_mul σ i j)
  rw [placeMul,placeMul] at hm
  calc
    _ = ((placeAction d σ)ᴴ * (placeAction d σ * placeAction d (Equiv.swap i j))).trace := by
      rw [← Matrix.mul_assoc,placeUnitary,Matrix.one_mul]
    _ = _ := by
      rw [hm,trace_mul_comm,Matrix.mul_assoc,_root_.mul_eq_one_comm.mp (placeUnitary d σ),
        Matrix.mul_one]

theorem swapTrace (d : ℕ) (i j : Fin (n+1)) (h : i ≠ j) :
    (placeAction d (Equiv.swap i j)).trace = (d : ℂ)^n := by
  let σ := Equiv.swap i 0
  have hi : σ i = 0 := Equiv.swap_apply_left _ _
  have hj : σ j ≠ 0 := (σ.injective.ne (Ne.symm h)).trans_eq hi
  rw [swapTraceMove d σ,hi]
  generalize σ j = p at hj ⊢
  cases p using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ k => exact frontTraceOne d k

theorem swapMixed (hd : 0 < d) (i j : Fin n) (h : i ≠ j) :
    (placeAction d (Equiv.swap i j)).trace / (d : ℂ)^n = (d : ℂ)⁻¹ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    rw [swapTrace d i j h,pow_succ]
    have hne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    field_simp

end
end TrimmedKeyl487
