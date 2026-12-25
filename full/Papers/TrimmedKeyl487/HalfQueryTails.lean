import Papers.TrimmedKeyl487.HalfQueryConstants

open QIT Matrix MeasureTheory NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}
variable [NeZero d] {ρ A : CMatrix (Fin d)} {r : ℕ} {x ε F : ℝ}

theorem halfQueryTails (hp : ρ.PosSemidef) (hρ : ρ.trace = 1) (hn : 0 < n) (hr : ρ.rank ≤ r)
    (ha : A.IsHermitian) (hb : ‖A‖ ≤ 1) (hf : ((centered A)ᴴ * centered A).trace.re ≤ F)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    let b := listTailTerm n ε ((min (cutoff d n) r : ℕ)*F)
    (recordLaw hp n).real {z | (jCount z : ℝ) ≤ n*ε/8 ∧ ε < TKBounds.queryError decoder ρ A z} ≤ b ∧
    (recordLaw hp n).real {z | (jCount z : ℝ) ≤ n*ε/8 ∧ ε < -TKBounds.queryError decoder ρ A z} ≤ b := by
  have hh := goodTwoTails hp hρ hn hr (halfStar ha) (halfBound ha hb) (halfTrace A)
    (show 0 < ε/2 by positivity) (by linarith)
  obtain ⟨hv,hu⟩ := halfQueryBudget ha hf
  have hk := (halfQueryConstants hn (Nat.cast_nonneg (min (cutoff d n) r)) hv hu ε).2.2.2.2
  simp_rw [show (n:ℝ)*(ε/2)/4 = n*ε/8 by ring,
    ← (halfQueryEvents hρ hn A ε _).2.2.1,← (halfQueryEvents hρ hn A ε _).2.2.2] at hh
  exact ⟨hh.1.trans hk,hh.2.trans hk⟩

end
end TrimmedKeyl487
