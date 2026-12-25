import Papers.TrimmedKeyl487.BudgetConfidence

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}
variable {M : ℕ} {δ : ℝ}

theorem recordConfidence (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (hn : 0 < n) (hr : ρ.rank ≤ r)
    (hm : 1 ≤ M) (L : Fin M → CMatrix (Fin d)) (ha : ∀ i, (L i).IsHermitian)
    (hb : ∀ i, ‖L i‖ ≤ 1) (hf : ∀ i, ((centered (L i))ᴴ * centered (L i)).trace.re ≤ F)
    (he : 0 < ε) (he1 : ε ≤ 1) (hd : 0 < δ) (hd1 : δ < 1) (hF : 0 ≤ F)
    (hbudget : 256 * TKBounds.rate r F (Real.log (2*M/δ)) ε ≤ n) :
    (recordLaw hp n).real (badList ρ L ε) ≤ δ := by
  have hk : (cutoff d n : ℝ) ≤ 12 * Real.sqrt n :=
    (Nat.cast_le.mpr (min_le_right d ⌈4 * Real.exp 1 * Real.sqrt n⌉₊)).trans (budgetCeiling n hn)
  obtain ⟨_,_,_,h1,h2,h3,_,h4,h5,h6⟩ := budgetConfidence hm (Nat.cast_pos.mpr hn)
    (Nat.cast_nonneg r) hF he he1 hd hd1 (Nat.cast_nonneg (min (cutoff d n) r))
    (Nat.cast_le.mpr (min_le_right _ _)) ((Nat.cast_le.mpr (min_le_left _ _)).trans hk) hbudget
  refine (recordUnionBound hp hρ hn hr L ha hb hf he he1).trans ?_
  exact (add_le_add (h1.trans (h2.trans_le h3)) (h4.trans (h5.trans_le h6))).trans_eq
    (add_halves δ)

end
end TrimmedKeyl487
