import Papers.TrimmedKeyl487.RealNetControl
import Papers.TrimmedKeyl487.SignCorrelation
import Mathlib.Analysis.Complex.ExponentialBounds

open Matrix Finset
open scoped Matrix.Norms.L2Operator RealInnerProductSpace
namespace TrimmedKeyl487
noncomputable section
variable {m s : ℕ}

theorem signPairNet (hm : 0 < m) (s : ℕ) :
    finiteChance (fun x : SignWord m s => 10 < ‖signMat x‖) ≤
      2 * 9^(m+s) * Real.exp (-25*m/2) := by
  obtain ⟨U,hU,hu,hc⟩ := realQuarterNet m
  obtain ⟨W,hW,hw,hd⟩ := realQuarterNet s
  let P := fun (p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin s))
    (x : SignWord m s) => 5 < |⟪p.1, toEuclideanLin (signMat x) p.2⟫|
  have h : ∀ x : SignWord m s, 10 < ‖signMat x‖ → ∃ p ∈ U ×ˢ W, P p x := by
    intro x hx
    by_contra he
    have hb : ∀ v ∈ U, ∀ z ∈ W, |⟪v,toEuclideanLin (signMat x) z⟫| ≤ 5 := by
      intro v hv z hz
      exact le_of_not_gt fun hp => he ⟨(v,z),mem_product.mpr ⟨hv,hz⟩,hp⟩
    exact (not_le.mpr hx) ((realNetControls _ (by norm_num) hu hc hd hb).trans (by norm_num))
  refine (chanceMono h).trans ((chanceUnion _ _).trans ?_)
  calc
    _ ≤ ∑ _ ∈ U ×ˢ W, 2 * Real.exp (-25*m/2) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hv,hz⟩ := mem_product.mp hp
      exact signBilinearTail hm (hu p.1 hv) (hw p.2 hz)
    _ = 2 * (U ×ˢ W).card * Real.exp (-25*m/2) := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ _ := by
      have hpk : ((U ×ˢ W).card:ℝ) ≤ 9^(m+s) := by
        rw [card_product,pow_add]
        exact_mod_cast Nat.mul_le_mul hU hW
      gcongr

theorem signNetLoss (hm : 0 < m) :
    2 * 9^(2*m) * Real.exp (-25*m/2) < 1/2 := by
  have h1 : (4:ℝ) * 9^2 < Real.exp (25/2) := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) Real.exp_one_gt_two.le 10
    rw [← Real.exp_nat_mul] at h
    have ht := h.trans (Real.exp_le_exp.mpr (by norm_num : ((10:ℕ):ℝ)*1 ≤ 25/2))
    linarith
  have h2 : (4:ℝ) * 9^(2*m) < Real.exp (25*m/2) := by
    rw [show (25:ℝ)*m/2 = m*(25/2:ℝ) by ring,Real.exp_nat_mul,pow_mul]
    have h3 : (4:ℝ) ≤ 4^m := le_self_pow₀ (by norm_num) hm.ne'
    refine (mul_le_mul_of_nonneg_right h3 (by positivity)).trans_lt ?_
    rw [← mul_pow]
    exact pow_lt_pow_left₀ h1 (by norm_num) hm.ne'
  rw [neg_mul,neg_div,Real.exp_neg,← div_eq_mul_inv,
    div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

theorem signOpTail (hm : 0 < m) (hsm : s ≤ m) :
    finiteChance (fun x : SignWord m s => 10 < ‖signMat x‖) ≤
      2 * 9^(2*m) * Real.exp (-25*m/2) ∧
    2 * 9^(2*m) * Real.exp (-25*m/2) < 1/2 := by
  refine ⟨(signPairNet hm s).trans ?_,signNetLoss hm⟩
  have hh : m+s ≤ 2*m := by omega
  gcongr
  norm_num

end
end TrimmedKeyl487
