import Papers.TrimmedKeyl487.GradientRow
import Papers.TrimmedKeyl487.ReflectionScale

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

theorem gradientScale (C : ℝ) :
    ∃ (n : ℕ) (A : CMatrix (Fin 2)), 0 < n ∧
      rowCount (d:=2) (flatTwo n) = 1 ∧ A.IsHermitian ∧ ‖A‖ = 1 ∧ A.trace = 0 ∧
      (A*A).trace.re = 2 ∧
      ∀ U : FlagUnitary 2, C * (rowCount (d:=2) (flatTwo n):ℝ) * (A*A).trace.re <
        gradientEnvelope (flatTwo n) A U := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (2*C))
  obtain ⟨h0,hc⟩ := max_lt_iff.mp hn
  have hn' : 0 < n := by exact_mod_cast h0
  let P := randomProjector (show 1 ≤ 2 by decide) 1
  have hp : isPlane 1 P := randomPlane _ _
  obtain ⟨ha,hb⟩ := reflectionProps hp
  have he : (reflectionMatrix P * reflectionMatrix P).trace.re = 2 := by
    rw [hb,trace_one,Fintype.card_fin,Complex.natCast_re]; norm_num
  refine ⟨n,reflectionMatrix P,hn',flatTwoRows hn',ha,reflectionNorm (s:=1) hp,
    reflectionTraceless (s:=1) hp,he,?_⟩
  intro U
  rw [flatTwoEnvelope hn' _ hb,flatTwoRows hn',Nat.cast_one,he]
  linarith

end
end TrimmedKeyl487
