import Papers.TrimmedKeyl487.RateChart
import Papers.TrimmedKeyl487.RateRegions

namespace TrimmedKeyl487
noncomputable section
variable {P r F : ℝ}

def regimeX (P r : ℝ) := (5/2:ℝ) * Real.log r / (Real.log P/2)

def regimeY (P F : ℝ) := (21/10:ℝ) * Real.log F / (Real.log P/2)

theorem diagramLines (hr : 0 < r) (hf : 0 < F) (hp : 1 < P) :
    let x := regimeX P r
    let y := regimeY P F
    (r*F = P ↔ x/(5/2) + y/(21/10) = 2) ∧
    (F = Real.sqrt P ↔ y = 21/10) ∧
    (r = criticalRank F P ↔ 3*x/(5/2) = y/(21/10)+2) := by
  have h0 := Real.log_pos hp
  obtain ⟨h1,h2,h3⟩ := chartLogLines hr hf (zero_lt_one.trans hp)
  dsimp only [regimeX,regimeY]
  rw [h1,h2,h3]
  refine ⟨?_,?_,?_⟩ <;> constructor <;> intro h <;> field_simp at * <;> linarith

theorem diagramTriple (hp : 1 < P) :
    regimeX P (Real.sqrt P) = 5/2 ∧ regimeY P (Real.sqrt P) = 21/10 := by
  have h0 := Real.log_pos hp
  rw [regimeX,regimeY,Real.log_sqrt (zero_le_one.trans hp.le)]
  constructor <;> field_simp

theorem diagramEndpoints :
    (0:ℝ)/(5/2) + (42/10)/(21/10) = 2 ∧
    (5/2:ℝ)/(5/2) + (21/10)/(21/10) = 2 ∧
    3*(5/2:ℝ)/(5/2) = (21/10)/(21/10)+2 ∧
    3*(250/63:ℝ)/(5/2) = (58/10)/(21/10)+2 ∧
    (397/100:ℝ) - 250/63 = 11/6300 ∧ (11/6300:ℝ) < 1/200 := by
  norm_num

end
end TrimmedKeyl487
