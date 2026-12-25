import Papers.TrimmedKeyl487.ReflectionList

open QIT Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section
variable {s n : ℕ} {P : CMatrix (Fin (2*s))}

theorem reflectionCost [NeZero s] [NeZero (2*s)] (hn : 0 < n) (hp : isPlane s P)
    (K : Kernel (Outcome (2*s) n) Bool) [IsMarkovKernel K]
    (h : (2:ℝ)/3 ≤ ((K ∘ₘ planeRecordLaw n s P).real {true} +
        (K ∘ₘ planeRecordLaw n s (1-P)).real {false}) / 2) :
    Real.sqrt (((centered (reflectionMatrix P))ᴴ * centered (reflectionMatrix P)).trace.re) / 3 ≤ n := by
  rw [reflectionBudget hp]
  have he := h.trans (reflectionBarrier hn (Nat.pos_of_ne_zero (NeZero.ne s)) hp K)
  have hp' : 0 < Real.sqrt ((2*s:ℕ):ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _)))
  have hu : (1:ℝ)/6 ≤ n/(2*Real.sqrt ((2*s:ℕ):ℝ)) := by linarith
  linarith [(le_div_iff₀ (by positivity : (0:ℝ) < 2*Real.sqrt ((2*s:ℕ):ℝ))).mp hu]

end
end TrimmedKeyl487
