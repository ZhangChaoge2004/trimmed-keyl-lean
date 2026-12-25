import Papers.TrimmedKeyl487.Blocks
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Normed.Module.FiniteDimension

open QIT QIT.TensorPower Matrix NormedSpace
open scoped Matrix.Norms.Operator

namespace TrimmedKeyl487

noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem expCompression (A : CMatrix ι) (B : CMatrix κ) (W : Matrix ι κ ℂ)
    (hw : Wᴴ * W = 1) (h : A * W = W * B) :
    Wᴴ * exp A * W = exp B := by
  have hp (k : ℕ) : A ^ k * W = W * B ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h,
        Matrix.mul_assoc, ← pow_succ']
  let C : CMatrix ι →ₗ[ℝ] CMatrix κ :=
    (mulRightLinearMap κ ℝ W).comp (mulLeftLinearMap ι ℝ Wᴴ)
  have hk (k : ℕ) : C (A ^ k) = B ^ k := by
    change Wᴴ * A ^ k * W = _
    rw [Matrix.mul_assoc, hp, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  have hm := (exp_series_hasSum_exp' (𝕂 := ℝ) A).map C C.continuous_of_finiteDimensional
  simp only [Function.comp_def, map_smul, hk] at hm
  exact hm.unique (exp_series_hasSum_exp' (𝕂 := ℝ) B)

/-- 由指数保持像空间，在零点求导得生成元保持像空间。 -/
theorem generatorCompression (A : CMatrix ι) (W : Matrix ι κ ℂ)
    (hw : Wᴴ * W = 1) (h : ∀ t : ℝ, ∃ B : CMatrix κ, exp (t • A) * W = W * B) :
    A * W = W * (Wᴴ * A * W) := by
  let P := W * Wᴴ
  have pW : P * W = W := by
    dsimp only [P]
    rw [Matrix.mul_assoc, hw, Matrix.mul_one]
  have he : (fun t : ℝ => P * (exp (t • A) * P)) =
      (fun t : ℝ => exp (t • A) * P) := by
    funext t
    obtain ⟨B, hb⟩ := h t
    rw [show exp (t • A) * P = W * B * Wᴴ by
      change exp (t • A) * (W * Wᴴ) = _
      rw [← Matrix.mul_assoc, hb], ← Matrix.mul_assoc, ← Matrix.mul_assoc, pW]
  have hd : HasDerivAt (fun t : ℝ => exp (t • A) * P) (A * P) 0 := by
    simpa only [zero_smul, exp_zero, Matrix.one_mul] using!
      (hasDerivAt_exp_smul_const A (0 : ℝ)).mul_const P
  have hleft : HasDerivAt (fun t : ℝ => P * (exp (t • A) * P)) (P * (A * P)) 0 :=
    hd.const_mul P
  rw [he] at hleft
  have hgen := congrArg (· * W) (hd.unique hleft)
  rw [Matrix.mul_assoc, pW, Matrix.mul_assoc, Matrix.mul_assoc A, pW] at hgen
  simpa only [P, Matrix.mul_assoc] using hgen

variable {α : Type} [Fintype α] {H : α → Type} [∀ a, Fintype (H a)]
    [∀ a, DecidableEq (H a)] {m : α → ℕ} {n : ℕ}
    (b : CopyBlocks ι α H m n)

theorem blockGeneratorAction (A : CMatrix ι) (a : α) (j : Fin (m a)) :
    copyGenerator A n * b.W a j = b.W a j * ((b.W a j)ᴴ * copyGenerator A n * b.W a j) := by
  apply generatorCompression _ _ (b.iso a j)
  intro t
  rw [expCopyGenerator]
  exact ⟨b.act a (exp (t • A)), b.intertwine _ a j⟩

theorem blockImageExp (A : CMatrix ι) (a : α) (j : Fin (m a)) (t : ℝ) :
    b.act a (exp (t • A)) = exp (t • ((b.W a j)ᴴ * copyGenerator A n * b.W a j)) := by
  rw [← blockCompression b _ a j, ← expCopyGenerator]
  apply expCompression _ _ _ (b.iso a j)
  rw [Matrix.smul_mul, blockGeneratorAction, Matrix.mul_smul]

def blockGenerator (A : CMatrix ι) (a : α) : CMatrix (H a) :=
  if h : 0 < m a then
    (b.W a ⟨0,h⟩)ᴴ * copyGenerator A n * b.W a ⟨0,h⟩
  else 0

/-- U205–208。无额外的迹恒等式或指数的交织前提，仍需要一组共同分块。 -/
theorem blockGeneratorTrace {ρ A : CMatrix ι} (hρ : ρ.IsHermitian)
    (hA : A.IsHermitian) (t : ℝ) :
    (∑ a, (blockState b a ρ * exp (t • blockGenerator b A a)).trace.re) =
      (ρ * exp (t • A)).trace.re ^ n := by
  refine Eq.trans ?_ (blockExponentialTest b hρ hA t)
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : 0 < m a
  · rw [blockGenerator, dite_eq_left h, ← blockImageExp]
  · have hm : m a = 0 := Nat.eq_zero_of_not_pos h
    rw [blockMultiplicity, hm, zero_smul, Matrix.zero_mul, Matrix.zero_mul]

end
end TrimmedKeyl487
