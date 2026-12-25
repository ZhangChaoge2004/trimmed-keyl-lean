import Papers.TrimmedKeyl487.OriginalTest

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {d m n r a : ℕ} {Y : Type} [MeasurableSpace Y] {F ε c : ℝ}

def validList (F : ℝ) (A : Fin a → CMatrix (Fin d)) : Prop :=
  ∀ i, (A i).IsHermitian ∧ ‖A i‖ ≤ 1 ∧
    let C := A i - ((A i).trace / (d : ℂ)) • (1 : CMatrix (Fin d))
    (Cᴴ*C).trace.re ≤ F

def listAccuracy (M : GeneralPOVM Y (Word d n)) (r : ℕ) (ε c : ℝ)
    (A : Fin a → CMatrix (Fin d)) (D : Kernel Y (Fin a → ℝ)) : Prop :=
  ∀ (ρ : CMatrix (Fin d)) (hp : ρ.PosSemidef), ρ.trace = 1 → ρ.rank ≤ r →
    1-c ≤ (D ∘ₘ stateBorn M hp).real (closeEstimates ε (fun i => (ρ*A i).trace.re))

def fixedSuccess (M : GeneralPOVM Y (Word d n)) (r a : ℕ) (F ε c : ℝ) : Prop :=
  ∀ A : Fin a → CMatrix (Fin d), validList F A →
    ∃ D : Kernel Y (Fin a → ℝ), IsMarkovKernel D ∧ listAccuracy M r ε c A D

theorem plantedListValid (h : m ≤ d) (hm : 0 < m) (hf : (m : ℝ) ≤ F)
    {y : Fin a → CMatrix (Fin m)} (hy : ∀ i, (y i).IsHermitian) :
    validList F (fun i => plantedQuery h (y i)) := by
  intro i
  obtain ⟨ha,hb,hc,hd⟩ := plantedValid h hm (hy i)
  exact ⟨ha,hb,hc.trans (hd.trans hf)⟩

theorem scaledQuery (h : m ≤ d) (Y : CMatrix (Fin m)) :
    plantedQuery h ((14:ℝ) • clipQuery Y) = (7/8:ℝ) • plantedQuery h Y := by
  have hn : ‖(14:ℝ) • clipQuery Y‖ ≤ 16 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 14)]
    linarith only [clipNorm Y]
  have hx : clipScale ((14:ℝ) • clipQuery Y) = 16 := max_eq_left hn
  unfold plantedQuery
  rw [clipQuery,hx,smul_smul,show (16:ℝ)⁻¹ * 14 = 7/8 by norm_num]
  rw [zeroPad,zeroPad,Matrix.mul_smul,Matrix.smul_mul]

theorem scaledListValid (h : m ≤ d) (hm : 0 < m) (hf : (m : ℝ) ≤ F)
    {y : Fin a → CMatrix (Fin m)} (hy : ∀ i, (y i).IsHermitian) :
    validList F (fun i => (7/8:ℝ) • plantedQuery h (y i)) := by
  simp_rw [← scaledQuery]
  exact plantedListValid h hm hf fun i => (clipHermitian (hy i)).smul (star_trivial _)

end
end TrimmedKeyl487
