import QIT.States.Geometry.FuchsVdG
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section

def twoVector (x y : ℝ) (h : x^2+y^2 = 1) : PureVector (Fin 2) where
  amp i := if i = 0 then x else y
  trace_rankOne_eq_one := by
    rw [rankOneMatrix_trace,dotProduct,Fin.sum_univ_two]
    simp only [ite_true,one_ne_zero,ite_false,Complex.star_def,Complex.conj_ofReal,← sq]
    exact_mod_cast h

theorem oppositeOverlap (x y : ℝ) (h : x^2+y^2 = 1) :
    (twoVector x y h).overlap (twoVector x (-y) (by rwa [neg_sq])) =
      ((1-2*y^2:ℝ) : ℂ) := by
  rw [PureVector.overlap,Fin.sum_univ_two]
  simp only [twoVector,ite_true,one_ne_zero,ite_false,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  linarith

theorem twoSquared (x y : ℝ) (h : x^2+y^2 = 1) :
    (twoVector x y h).overlapSq (twoVector x (-y) (by rwa [neg_sq])) =
      (1-2*y^2)^2 := by
  rw [PureVector.overlapSq,oppositeOverlap,Complex.normSq_ofReal]
  ring

end
end TrimmedKeyl487
