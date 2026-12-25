import Papers.TrimmedKeyl487.SignMGF
import Papers.TrimmedKeyl487.FiniteChance

namespace TrimmedKeyl487
variable {I : Type} [Fintype I] [DecidableEq I]

theorem signTail (c : I → ℝ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    finiteChance (fun x => b < signSum c x) ≤
      Real.exp (t^2*(∑ i, c i ^ 2)/2 - t*b) :=
  chanceChernoff (signSum c) ht b _ (signMGF c t)

theorem signTwoTails (c : I → ℝ) (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    finiteChance (fun x => b < |signSum c x|) ≤
      2 * Real.exp (t^2*(∑ i, c i ^ 2)/2 - t*b) := by
  have hn (x : I → Bool) : signSum (-c) x = -signSum c x := by
    simp only [signSum,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]
  have h := signTail (-c) b ht
  simp only [Pi.neg_apply,neg_sq] at h
  rw [two_mul]
  refine (chanceMono ?_).trans ((chanceOr _ _).trans (add_le_add (signTail c b ht) h))
  intro x hx
  rw [hn]
  exact lt_abs.mp hx

theorem signAgreement (x : I → Bool) :
    finiteChance (fun y : I → Bool =>
      (Fintype.card I : ℝ) / 2 < ∑ i, signBit (x i) * signBit (y i)) ≤
    Real.exp (-(Fintype.card I:ℝ)/8) := by
  have h := signTail (fun i => signBit (x i)) ((Fintype.card I : ℝ) / 2)
    (show (0:ℝ) ≤ 1/2 by norm_num)
  simp only [signBitSquare,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  refine h.trans_eq ?_
  congr 1
  ring

end TrimmedKeyl487
