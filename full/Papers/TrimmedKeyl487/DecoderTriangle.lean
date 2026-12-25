import Papers.TrimmedKeyl487.DecoderParts

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {H : ℕ}

theorem sqrtSumSplit (x y z : Fin H → ℝ) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ i, x i ≤ y i + z i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, y i ^ 2) + Real.sqrt (∑ i, z i ^ 2) := by
  have bound : (∑ i, x i^2) ≤ ∑ i, (y i + z i)^2 :=
    Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (hx i) (h i) _
  refine (Real.sqrt_le_sqrt bound).trans ?_
  have step := norm_add_le (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin H)) (WithLp.toLp 2 z)
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq,EuclideanSpace.norm_eq] at step
  simpa only [PiLp.add_apply,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs] using step

theorem decoderTriangle {I : Type} [Fintype I] [DecidableEq I]
    (E : POVM (Fin H) I) (v : Fin H → PureVector I)
    {P : CMatrix I} (hs : Pᴴ = P) (hi : P * P = P)
    (hl : ∀ i, ‖WithLp.toLp 2 ((1-P) *ᵥ (v i).amp)‖^2 ≤ 1/100) :
    Real.sqrt ((∑ i, ((v i).state.matrix * E.effects i).trace.re) / (H:ℝ)) ≤
      Real.sqrt ((∑ i, (E.effects i * P).trace.re) / (H:ℝ)) + 1/10 := by
  have h := sqrtSumSplit
    (fun i => effectLength (E.effects i) (v i).amp)
    (fun i => effectLength (E.effects i) (P *ᵥ (v i).amp))
    (fun i => effectLength (E.effects i) ((1-P) *ᵥ (v i).amp))
    (fun _ => norm_nonneg _) (fun i => effectSplit _ _ _)
  rw [lengthsTotal E v] at h
  have hh := h.trans (add_le_add (Real.sqrt_le_sqrt (lengthsRetained E v hs hi))
    (Real.sqrt_le_sqrt (lengthsLost E v hl)))
  by_cases hH : H = 0
  · simp [hH]
  have ht : 0 < Real.sqrt (H:ℝ) := Real.sqrt_pos.mpr (by positivity)
  rw [Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ H),
    Real.sqrt_div' _ (by positivity : (0:ℝ) ≤ H),div_le_iff₀ ht,
    add_mul,div_mul_cancel₀ _ ht.ne']
  rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ H),
    show (100:ℝ) = 10^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)] at hh
  linarith

end
end TrimmedKeyl487
