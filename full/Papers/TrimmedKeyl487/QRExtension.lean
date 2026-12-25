import Papers.TrimmedKeyl487.QRTest
import Papers.TrimmedKeyl487.Representation
import Papers.TrimmedKeyl487.ModelPath

open QIT Matrix NormedSpace
open scoped Matrix.Norms.Operator
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ} (h : Fin k → Fin (d+1))

theorem qrExtension (a : Diagram d n) :
    (∀ i j, AnalyticOnNhd ℂ (fun X => modelAction (heights a) X i j) Set.univ) ∧
    (∀ X Y, X * Y = 1 → modelAction (heights a) X * modelAction (heights a) Y = 1 ∧
      modelAction (heights a) Y * modelAction (heights a) X = 1) ∧
    (∀ B, repGenerator a B = modelGen (heights a) B) ∧
    (∀ B (s : ℝ), modelAction (heights a) (exp (s • B)) = exp (s • modelGen (heights a) B)) := by
  refine ⟨fun i j => ?_,repInverse a,fun B => ?_,modelExp _⟩
  · exact (repHolomorphic a i j)
  · exact modelGeneratorWires _ (diagramOrder a) B

def qrCharacter (R : CMatrix (Fin d)) := ∏ i, R i i ^ rowSize h i

theorem qrCharacterStar {R : CMatrix (Fin d)} (hp : qrPositive R) :
    star (qrCharacter h R) = qrCharacter h R := by
  rw [qrCharacter,star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  obtain ⟨r,_,hr⟩ := hp i
  rw [hr,star_pow,Complex.star_def,Complex.conj_ofReal]

end
end TrimmedKeyl487
