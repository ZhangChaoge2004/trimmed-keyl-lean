import Papers.TrimmedKeyl487.PairedInputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {v w : PureVector I} {ε : ℝ}

theorem fidelityGap (h : v.overlap w = 0) (he : 0 < ε) (hs : ε ≤ 1/1024) :
    ∃ ψ φ : PureVector I,
      1/2 + ε < ψ.state.squaredFidelity v.state ∧
      φ.state.squaredFidelity v.state < 1/2 - ε ∧
      ψ.overlapSq φ = (1-8*ε^2)^2 := by
  let x := Real.sqrt (1-4*ε^2)
  have hx : x^2 = 1-4*ε^2 := Real.sq_sqrt (by nlinarith [mul_self_le_mul_self he.le hs])
  have hp : 1/2 < x := (Real.lt_sqrt (by norm_num)).mpr
    (by nlinarith [mul_self_le_mul_self he.le hs])
  let a := (x+2*ε)/Real.sqrt 2
  let b := (x-2*ε)/Real.sqrt 2
  have ha : a^2 = 1/2+2*ε*x := by
    unfold a
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    nlinarith
  have hb : b^2 = 1/2-2*ε*x := by
    unfold b
    rw [div_pow,Real.sq_sqrt (by norm_num)]
    nlinarith
  have ht : a^2+b^2 = 1 := by linarith
  refine ⟨pairedInput h a b ht,pairedInput h b a (by linarith),?_,?_,?_⟩
  · rw [pairedFidelity,ha]
    nlinarith
  · rw [pairedFidelity,hb]
    nlinarith
  · rw [pairedOverlap]
    congr 1
    unfold a b
    rw [div_mul_div_comm,div_mul_div_comm,← sq,Real.sq_sqrt (by norm_num)]
    nlinarith

end
end TrimmedKeyl487
