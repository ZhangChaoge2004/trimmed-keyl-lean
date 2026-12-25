import Papers.TrimmedKeyl487.ContentOp

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def boxProduct (b : ℕ) (lam : Fin d → ℕ) : ℂ :=
  ∏ i : Fin d, ∏ j ∈ Finset.range (lam i), ((b : ℂ) + j - i.val)

theorem boxProductZero (b : ℕ) :
    boxProduct b (fun _ : Fin d => 0) = 1 := by simp [boxProduct]

theorem boxProductAdd (b : ℕ) (mu : Fin d → ℕ) (i : Fin d) :
    boxProduct b (addRow mu i) = ((b : ℂ) + mu i - i.val) * boxProduct b mu := by
  classical
  have he (k : Fin d) :
      (∏ j ∈ Finset.range (addRow mu i k), ((b : ℂ) + j - k.val)) =
      (if k = i then ((b : ℂ) + mu i - i.val) else 1) *
        (∏ j ∈ Finset.range (mu k), ((b : ℂ) + j - k.val)) := by
    by_cases h : k = i
    · subst k
      rw [addRow,ite_eq_left rfl,ite_eq_left rfl,Nat.add_comm,Finset.prod_range_succ,mul_comm]
    · simp [addRow,h]
  simp only [boxProduct,he,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]

theorem contentSlice (b : ℕ) (x : Word d (n+1) → ℂ) (i : Fin d) :
    sliceAt (contentOp b d (n+1) *ᵥ x) i =
      contentOp b d n *ᵥ ((b : ℂ) • sliceAt x i + sliceAt (headExchange d n *ᵥ x) i) := by
  let y : Fin d × Word d n → ℂ := x
  let B := (b : ℂ) • (1 : CMatrix (Fin d × Word d n)) + headExchange d n
  let A := (1 : CMatrix (Fin d)) ⊗ₖ contentOp b d n
  let take : (Fin d × Word d n → ℂ) → (Word d n → ℂ) := fun v u => v (i,u)
  have he : take (B *ᵥ y) = (b : ℂ) • sliceAt x i + sliceAt (headExchange d n *ᵥ x) i := by
    unfold B
    rw [add_mulVec,smul_mulVec,one_mulVec]
    rfl
  rw [← he,contentStep]
  change take ((A * B) *ᵥ y) = _
  rw [← mulVec_mulVec]
  exact funext (tailAction (contentOp b d n) (B *ᵥ y) i)

theorem contentLeading (b : ℕ) {lam : Fin d → ℕ} {x : Word d n → ℂ} {w : Word d n}
    (hx : Highest lam x) (hw : Leading x w) :
    (contentOp b d n *ᵥ x) w = boxProduct b lam * x w := by
  induction n generalizing lam with
  | zero =>
    have he : lam = fun _ => 0 := (weightSupport.mp hx.1 _ hw.1).symm
    rw [contentEmpty,one_mulVec,he,boxProductZero,one_mul]
  | succ n ih =>
    obtain ⟨i,u⟩ := w
    have htail := highestTail hx hw
    have hi := ih htail (leadingTail hw)
    have he : lam = addRow (weight n u) i := (weightSupport.mp hx.1 _ hw.1).symm
    change sliceAt (contentOp b d (n+1) *ᵥ x) i u = boxProduct b lam * sliceAt x i u
    rw [contentSlice,leadingExchange hx hw,← add_smul,mulVec_smul,Pi.smul_apply,smul_eq_mul,
      hi,he,boxProductAdd]
    ring

end
end TrimmedKeyl487
