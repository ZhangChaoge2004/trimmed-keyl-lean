import Papers.TrimmedKeyl487.GoodCenteredMoment

open MeasureTheory
namespace TrimmedKeyl487
variable {N V x t : ℝ}

theorem chernoffParameter (hN : 0 < N) (hx : 0 < x) (hx1 : x ≤ 1) (hV : 0 ≤ V) :
    let t := N*x/(4*(N+V))
    0 < t ∧ t ≤ x/4 ∧ x/4 ≤ 1/4 ∧ (1/4 : ℝ) ≤ 1/2 := by
  dsimp only
  refine ⟨by positivity,?_,by linarith,by norm_num⟩
  rw [div_le_iff₀ (by positivity : 0 < 4*(N+V))]
  nlinarith [mul_nonneg hx.le hV]

theorem chernoffExponent (hV : 0 ≤ V) (N t x : ℝ) :
    t*N*x/4 + (3*N/2+V)*t^2 - N*t*x ≤
      -(3/4)*t*N*x + (3/2)*(N+V)*t^2 := by
  linarith only [mul_nonneg hV (sq_nonneg t)]

theorem chernoffSubstitution (hN : 0 < N) (hV : 0 ≤ V) (x : ℝ) :
    let t := N*x/(4*(N+V));
    -(3/4)*t*N*x + (3/2)*(N+V)*t^2 = -(3*N^2*x^2)/(32*(N+V)) := by
  dsimp only
  field_simp [ne_of_gt (add_pos_of_pos_of_nonneg hN hV)]
  ring

end TrimmedKeyl487
