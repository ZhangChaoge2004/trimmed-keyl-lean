import Papers.TrimmedKeyl487.Tensor
import Mathlib.Analysis.Matrix.PosDef

open QIT QIT.TensorPower Matrix NormedSpace
open scoped ComplexOrder

namespace TrimmedKeyl487

noncomputable section

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H : α → Type} [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    {m : α → ℕ} {n : ℕ}

/-- 用同一个嵌入族处理所有单副本矩阵。这里尚未构造 Schur 基。 -/
structure CopyBlocks (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α]
    (H : α → Type) [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    (m : α → ℕ) (n : ℕ) where
  W : ∀ a, Fin (m a) → Matrix (TensorPower ι n) (H a) ℂ
  act : ∀ a, CMatrix ι → CMatrix (H a)
  iso : ∀ a j, (W a j)ᴴ * W a j = 1
  complete : ∑ a, ∑ j, W a j * (W a j)ᴴ = 1
  intertwine : ∀ (X : CMatrix ι) a j, tensorPowMatrix X n * W a j = W a j * act a X

variable (b : CopyBlocks ι α H m n)

def blockEffect (a : α) (E : CMatrix (TensorPower ι n)) : CMatrix (H a) :=
  ∑ j, (b.W a j)ᴴ * E * b.W a j

def blockState (a : α) (ρ : CMatrix ι) : CMatrix (H a) :=
  ∑ j, (b.W a j)ᴴ * tensorPowMatrix ρ n * b.W a j

theorem blockEffectPSD (a : α) {E : CMatrix (TensorPower ι n)} (hp : E.PosSemidef) :
    (blockEffect b a E).PosSemidef :=
  Matrix.posSemidef_sum _ fun j _ => hp.conjTranspose_mul_mul_same (b.W a j)

theorem blockStatePSD (a : α) {ρ : CMatrix ι} (hp : ρ.PosSemidef) :
    (blockState b a ρ).PosSemidef :=
  blockEffectPSD b a (tensorPowMatrix_posSemidef hp n)

theorem blockCompression (X : CMatrix ι) (a : α) (j : Fin (m a)) :
    (b.W a j)ᴴ * tensorPowMatrix X n * b.W a j = b.act a X := by
  rw [Matrix.mul_assoc, b.intertwine, ← Matrix.mul_assoc, b.iso, Matrix.one_mul]

theorem blockMultiplicity (ρ : CMatrix ι) (a : α) :
    blockState b a ρ = (m a) • b.act a ρ := by
  unfold blockState
  simp_rw [blockCompression]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- B58。对任意事件效应按重数压缩，直接恢复真实联合输入上的迹。 -/
theorem blockBorn (ρ : CMatrix ι) (E : CMatrix (TensorPower ι n)) :
    (∑ a, (blockEffect b a E * b.act a ρ).trace) = (E * tensorPowMatrix ρ n).trace := by
  calc
    _ = ∑ a, ∑ j, ((E * tensorPowMatrix ρ n) * (b.W a j * (b.W a j)ᴴ)).trace := by
      apply Finset.sum_congr rfl
      intro a _
      rw [blockEffect, Matrix.sum_mul, trace_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Matrix.mul_assoc (E * tensorPowMatrix ρ n),
        trace_mul_cycle (E * tensorPowMatrix ρ n) (b.W a j) (b.W a j)ᴴ]
      simp only [Matrix.mul_assoc, b.intertwine]
    _ = _ := by
      simp_rw [← trace_sum, ← Matrix.mul_sum]
      rw [b.complete, Matrix.mul_one]

theorem blockTest (ρ X : CMatrix ι) :
    (∑ a, (blockState b a ρ * b.act a X).trace) =
      (tensorPowMatrix ρ n * tensorPowMatrix X n).trace :=
  blockBorn b X (tensorPowMatrix ρ n)

theorem blockMass (ρ : CMatrix ι) :
    (∑ a, (blockState b a ρ).trace) = ρ.trace ^ n := by
  have h := blockBorn b ρ 1
  rw [Matrix.one_mul, traceCopies] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro a _
  unfold blockState blockEffect
  rw [Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [blockCompression, Matrix.mul_one, b.iso, Matrix.one_mul]

theorem blockZeroIffNoMass (a : α) {ρ : CMatrix ι} (hp : ρ.PosSemidef) :
    (blockState b a ρ).trace = 0 ↔ blockState b a ρ = 0 :=
  (blockStatePSD b a hp).trace_eq_zero_iff

/-- U205–208。先在表示上取单副本指数的像，再求各块的迹。 -/
theorem blockExponentialTest {ρ A : CMatrix ι} (hρ : ρ.IsHermitian)
    (hA : A.IsHermitian) (t : ℝ) :
    (∑ a, (blockState b a ρ * b.act a (exp (t • A))).trace.re) =
      (ρ * exp (t • A)).trace.re ^ n := by
  rw [← Complex.re_sum, blockTest, ← expCopyGenerator, realTraceExpCopies hρ hA]

theorem blockTraceNormalization {ρ : CMatrix ι} (ht : ρ.trace = 1) :
    (∑ a, (m a : ℂ) * (b.act a ρ).trace) = 1 := by
  have h := blockMass b ρ
  simp only [blockMultiplicity, trace_smul, ht, one_pow] at h
  simpa only [nsmul_eq_mul] using h

theorem blockCross {a a' : α} {j : Fin (m a)} {k : Fin (m a')}
    (orth : (b.W a j)ᴴ * b.W a' k = 0) (ρ : CMatrix ι) :
    (b.W a j)ᴴ * tensorPowMatrix ρ n * b.W a' k = 0 := by
  rw [Matrix.mul_assoc, b.intertwine, ← Matrix.mul_assoc, orth, Matrix.zero_mul]

/-- 只检查结构本身有实例。整空间一个块不提供 Schur 标签。 -/
def wholeSpace (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    CopyBlocks ι Unit (fun _ => TensorPower ι n) (fun _ => 1) n where
  W := fun _ _ => 1
  act := fun _ X => tensorPowMatrix X n
  iso := by intros; simp
  complete := by simp
  intertwine := by intros; simp

end
end TrimmedKeyl487
