import Papers.TrimmedKeyl487.HeightWitness

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ}

theorem heightNecessityFails {c B : ℝ} (hc : 0 < c) (hb : 0 < B) (m : ℕ) :
    ∃ (k : ℕ) (_ : NeZero (k^4)), m < k ∧ 9 ≤ k ∧ k^3 < k^4 ∧
      0 < heightFailure k ∧ heightFailure k < 1 ∧
      B * Real.sqrt ((k^4:ℕ):ℝ) < Real.log (1 / heightFailure k) ∧
      Real.log (1 / heightFailure k) < ((k^4:ℕ):ℝ) ∧
      ((k^3:ℕ):ℝ) < c * (Real.sqrt ((k^4:ℕ):ℝ) + Real.log (1 / heightFailure k)) ∧
      Nonempty (State (Fin (k^4))) ∧
      ∀ ρ : State (Fin (k^4)),
        (heightLaw ρ.pos (k^4) (k^4)).real {z | k^3 < columnHeight (rows z.1)} ≤ heightFailure k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (m:ℝ) 9) (Real.exp (max B c⁻¹)))
  obtain ⟨ha,he⟩ := max_lt_iff.mp hk
  obtain ⟨hm,h9⟩ := max_lt_iff.mp ha
  have hk' : 9 < k := by exact_mod_cast h9
  have hn : 0 < k := by omega
  have : NeZero (k^4) := ⟨by positivity⟩
  have hl := (Real.lt_log_iff_exp_lt (by positivity : (0:ℝ) < k)).mpr he
  obtain ⟨h1,h2,h3⟩ := heightSeparation hk'.le hc hb hl
  obtain ⟨h4,h5⟩ := heightFailureRange hk'.le
  exact ⟨k,inferInstance,by exact_mod_cast hm,hk'.le,pow_lt_pow_right₀ (by omega) (by decide),
    h4,h5,h1,h2,h3,heightWitness hk'.le⟩

end
end TrimmedKeyl487
