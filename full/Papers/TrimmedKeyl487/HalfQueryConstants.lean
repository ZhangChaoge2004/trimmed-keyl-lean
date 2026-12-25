import Papers.TrimmedKeyl487.HalfQueryEvents

namespace TrimmedKeyl487

noncomputable def listTailTerm (n : ℕ) (ε V : ℝ) :=
  Real.exp (-((n:ℝ)^2 * ε^2)/(64*(n+V)))

theorem halfQueryConstants {n : ℕ} (hn : 0 < n) {q V F : ℝ} (hq : 0 ≤ q)
    (hv : 0 ≤ V) (hf : V ≤ F/4) (ε : ℝ) :
    queryTail n (ε/2) (q*V) = Real.exp (-(3*(n:ℝ)^2*ε^2)/(128*(n+q*V))) ∧
      (1:ℝ)/64 < 3/128 ∧ (n:ℝ)+q*V ≤ n+q*(F/4) ∧
      (n:ℝ)+q*(F/4) ≤ n+q*F ∧ queryTail n (ε/2) (q*V) ≤ listTailTerm n ε (q*F) := by
  have hf0 : 0 ≤ F := by linarith
  have h₁ : (n:ℝ)+q*V ≤ n+q*(F/4) := by gcongr
  have h₂ : (n:ℝ)+q*(F/4) ≤ n+q*F := by gcongr; linarith
  have he : queryTail n (ε/2) (q*V) = Real.exp (-(3*(n:ℝ)^2*ε^2)/(128*(n+q*V))) := by
    unfold queryTail
    congr 1
    field_simp [show 0 < (n:ℝ)+q*V by positivity]
    ring
  refine ⟨he,by norm_num,h₁,h₂,?_⟩
  rw [he,listTailTerm,Real.exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
  have hd := mul_le_mul_of_nonneg_left (h₁.trans h₂)
    (show 0 ≤ (n:ℝ)^2 * ε^2 by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hd,show 0 ≤ (n:ℝ)^2*ε^2*(n+q*F) by positivity]

end TrimmedKeyl487
