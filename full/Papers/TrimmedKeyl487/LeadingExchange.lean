import Papers.TrimmedKeyl487.CasimirStep

open QIT QIT.TensorPower Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section

variable {d n : ℕ}

def addRow (mu : Fin d → ℕ) (i j : Fin d) : ℕ := (if j = i then 1 else 0) + mu j

theorem casimirAdd (mu : Fin d → ℕ) (i : Fin d) :
    casimirPairs (addRow mu i) - casimirPairs mu =
      (d : ℝ) + 2 * ((mu i : ℝ) - i.val) := by
  rw [casimirClosedForm,casimirClosedForm,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp only [addRow,ite_true,Nat.cast_add,Nat.cast_one]
    ring
  · intro j _ hj
    simp [addRow,hj]
  · simp

theorem casimirHead (i : Fin d) (u : Word d n) :
    (casimirPairs (weight (n+1) (i,u)) : ℂ) - d - (casimirPairs (weight n u) : ℂ) =
      2 * ((weight n u i : ℂ) - i.val) := by
  have h := congrArg Complex.ofReal (casimirAdd (weight n u) i)
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at h
  rw [show weight (n+1) (i,u) = addRow (weight n u) i from rfl,sub_right_comm,h,
    add_sub_cancel_left]

theorem casimirSlice (x : Word d (n+1) → ℂ) (i : Fin d) (v : Word d n) :
    (casimirOp d (n+1) *ᵥ x) (i,v) =
      (d : ℂ) * x (i,v) + (casimirOp d n *ᵥ sliceAt x i) v +
        2 * (headExchange d n *ᵥ x) (i,v) := by
  rw [casimirStep]
  let y : Fin d × Word d n → ℂ := x
  change (((d : ℂ) • (1 : CMatrix (Fin d × Word d n)) + (1 : CMatrix (Fin d)) ⊗ₖ
    casimirOp d n + (2 : ℂ) • headExchange d n) *ᵥ y) (i,v) = _
  rw [add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,Pi.add_apply,Pi.add_apply]
  exact congrArg (fun z => (d : ℂ) * x (i,v) + z + 2 * (headExchange d n *ᵥ x) (i,v))
    (tailAction (casimirOp d n) x i v)

theorem leadingExchange {lam : Fin d → ℕ} {x : Word d (n+1) → ℂ} {i : Fin d} {u : Word d n}
    (hx : Highest lam x) (h : Leading x (i,u)) :
    sliceAt (headExchange d n *ᵥ x) i =
      ((weight n u i : ℂ) - i.val) • sliceAt x i := by
  have hy := highestTail hx h
  have hw := weightSupport.mp hx.1 (i,u) h.1
  funext v
  have he := casimirSlice x i v
  rw [casimirHighest hx,casimirHighest hy,← hw] at he
  change (casimirPairs (weight (n+1) (i,u)) : ℂ) * x (i,v) =
    (d : ℂ) * x (i,v) + (casimirPairs (weight n u) : ℂ) * x (i,v) +
      2 * (headExchange d n *ᵥ x) (i,v) at he
  have hc := congrArg (fun z : ℂ => z * x (i,v)) (casimirHead i u)
  change (headExchange d n *ᵥ x) (i,v) = ((weight n u i : ℂ) - i.val) * x (i,v)
  linear_combination (norm := ring) (hc - he) / 2

end
end TrimmedKeyl487
