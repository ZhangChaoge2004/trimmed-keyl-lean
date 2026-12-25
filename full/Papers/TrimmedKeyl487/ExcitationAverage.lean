import Papers.TrimmedKeyl487.ExcitationCount

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem ampMass (v : PureVector α) : ∑ i, ‖v.amp i‖ ^ 2 = 1 := by
  have ht := congrArg Complex.re v.trace_rankOne_eq_one
  rw [rankOneMatrix_trace,dotProduct,Complex.re_sum] at ht
  simpa only [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,Complex.one_re] using ht

def excitationAvg (v : PureVector (Option α)) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ w : TensorPower (Option α) n, ‖(v.tensorPower n).amp w‖ ^ 2 *
    f (excitationCount (α := α) n w)

theorem avgConst (v : PureVector (Option α)) (n : ℕ) :
    excitationAvg v n (fun _ => 1) = 1 := by
  simp only [excitationAvg,mul_one]
  exact ampMass (v.tensorPower n)

theorem avgZero (v : PureVector (Option α)) (f : ℕ → ℝ) :
    excitationAvg v 0 f = f 0 := by
  have h (w : TensorPower (Option α) 0) : excitationCount (α := α) 0 w = 0 :=
    Nat.eq_zero_of_le_zero (excitationCount_le (α := α) 0 w)
  simp only [excitationAvg,h,← Finset.sum_mul,ampMass,one_mul]

theorem avgSucc (v : PureVector (Option α)) {p : ℝ} (hp : ‖v.amp none‖^2 = 1-p)
    (n : ℕ) (f : ℕ → ℝ) :
    excitationAvg v (n+1) f = (1-p) * excitationAvg v n f +
      p * excitationAvg v n (fun j => f (j+1)) := by
  have hs : (∑ i : α, ‖v.amp (some i)‖^2) = p := by
    have h := ampMass v
    rw [Fintype.sum_option,hp] at h
    linarith
  unfold excitationAvg
  change (∑ w : Option α × TensorPower (Option α) n,
    ‖v.amp w.1 * (v.tensorPower n).amp w.2‖ ^ 2 *
      f (excitationCount (α := α) (n+1) w)) = _
  rw [Fintype.sum_prod_type,Fintype.sum_option]
  simp only [norm_mul,mul_pow,excitationCount_none,excitationCount_some,mul_assoc,
    ← Finset.mul_sum,← Finset.sum_mul,hp,hs]

end
end TrimmedKeyl487
