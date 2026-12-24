import Papers.TrimmedKeyl487.Blocks
import Papers.TrimmedKeyl487.Permutation

open QIT QIT.TensorPower Matrix
open scoped ComplexOrder

namespace TrimmedKeyl487

noncomputable section

/-- 完备的有限自伴投影族自动两两正交。 -/
theorem resolutionOrthogonal {κ β : Type} [Fintype κ] [DecidableEq κ] [Fintype β]
    (P : β → CMatrix κ) (hh : ∀ i, (P i).IsHermitian) (hi : ∀ i, P i * P i = P i)
    (ht : ∑ i, P i = 1) {i j : β} (hne : i ≠ j) : P i * P j = 0 := by
  classical
  let f (k : β) := (P i * P k * P i).trace
  have hf (k : β) : f k = ((P i * P k) * (P i * P k)ᴴ).trace := by
    rw [conjTranspose_mul, (hh k).eq, (hh i).eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc (P i) (P k) (P k), hi]
  have pos (k : β) : 0 ≤ f k := by
    rw [hf]
    exact (Matrix.posSemidef_self_mul_conjTranspose _).trace_nonneg
  have hs : ∑ k, f k = f i := by
    dsimp only [f]
    rw [← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum, ht, Matrix.mul_one, hi, hi]
  have hrem : ∑ k ∈ Finset.univ.erase i, f k = 0 := by
    have e := Finset.sum_erase_add _ f (Finset.mem_univ i)
    rw [hs] at e
    exact add_right_cancel (e.trans (zero_add _).symm)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => pos k)).mp hrem j
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)
  rw [hf] at hz
  exact Matrix.trace_mul_conjTranspose_self_eq_zero_iff.mp hz

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    {H : α → Type} [∀ a, Fintype (H a)] [∀ a, DecidableEq (H a)]
    {m : α → ℕ} {n : ℕ} (b : CopyBlocks ι α H m n)

def copyProjection (i : Σ a, Fin (m a)) : CMatrix (TensorPower ι n) :=
  b.W i.1 i.2 * (b.W i.1 i.2)ᴴ

def labelProjection (a : α) : CMatrix (TensorPower ι n) :=
  ∑ j, copyProjection b ⟨a,j⟩

theorem copyProjHermitian (i : Σ a, Fin (m a)) : (copyProjection b i).IsHermitian :=
  (Matrix.posSemidef_self_mul_conjTranspose _).isHermitian

theorem copyProjIdem (i : Σ a, Fin (m a)) :
    copyProjection b i * copyProjection b i = copyProjection b i := by
  unfold copyProjection
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (b.W i.1 i.2), b.iso, Matrix.mul_one]

theorem copyProjOrthogonal {i j : Σ a, Fin (m a)} (h : i ≠ j) :
    copyProjection b i * copyProjection b j = 0 := by
  apply resolutionOrthogonal _ (copyProjHermitian b) (copyProjIdem b) _ h
  rw [Fintype.sum_sigma]
  exact b.complete

theorem embeddingOrthogonal {a a' : α} {j : Fin (m a)} {k : Fin (m a')}
    (h : (⟨a,j⟩ : Σ a, Fin (m a)) ≠ ⟨a',k⟩) : (b.W a j)ᴴ * b.W a' k = 0 := by
  have hz := copyProjOrthogonal b h
  have hp : (b.W a j)ᴴ * copyProjection b ⟨a,j⟩ = (b.W a j)ᴴ := by
    change (b.W a j)ᴴ * (b.W a j * (b.W a j)ᴴ) = _
    rw [← Matrix.mul_assoc, b.iso, Matrix.one_mul]
  have hq : copyProjection b ⟨a',k⟩ * b.W a' k = b.W a' k := by
    change b.W a' k * (b.W a' k)ᴴ * b.W a' k = _
    rw [Matrix.mul_assoc, b.iso, Matrix.mul_one]
  have he := congrArg (fun M => (b.W a j)ᴴ * M * b.W a' k) hz
  rw [← Matrix.mul_assoc, hp, Matrix.mul_assoc, hq, Matrix.mul_zero, Matrix.zero_mul] at he
  exact he

theorem copiesOffBlock {a a' : α} {j : Fin (m a)} {k : Fin (m a')}
    (h : (⟨a,j⟩ : Σ a, Fin (m a)) ≠ ⟨a',k⟩) (ρ : CMatrix ι) :
    (b.W a j)ᴴ * tensorPowMatrix ρ n * b.W a' k = 0 :=
  blockCross b (embeddingOrthogonal b h) ρ

theorem labelsComplete : ∑ a, labelProjection b a = 1 := b.complete

theorem labelHermitian (a : α) : (labelProjection b a).IsHermitian := by
  unfold labelProjection
  exact isSelfAdjoint_sum _ fun j _ => (copyProjHermitian b ⟨a,j⟩)

theorem labelIdem (a : α) : labelProjection b a * labelProjection b a = labelProjection b a := by
  classical
  unfold labelProjection
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_sum, Finset.sum_eq_single j]
  · exact copyProjIdem _ _
  · intro k _ h
    apply copyProjOrthogonal
    exact fun e => h (eq_of_heq (Sigma.mk.inj_iff.mp e).2.symm)
  · simp

theorem labelCommutes {ρ : CMatrix ι} (hρ : ρ.IsHermitian) (a : α) :
    Commute (labelProjection b a) (tensorPowMatrix ρ n) := by
  show _ * _ = _ * _
  unfold labelProjection
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let P := copyProjection b ⟨a,j⟩
  let D := tensorPowMatrix ρ n
  have h : P * D * P = D * P := by
    change b.W a j * (b.W a j)ᴴ * tensorPowMatrix ρ n * (b.W a j * (b.W a j)ᴴ) =
      tensorPowMatrix ρ n * (b.W a j * (b.W a j)ᴴ)
    rw [Matrix.mul_assoc _ (tensorPowMatrix ρ n), ← Matrix.mul_assoc (tensorPowMatrix ρ n),
      b.intertwine, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (b.W a j),
      b.iso, Matrix.mul_one]
  have h' := congrArg Matrix.conjTranspose h
  have hP : Pᴴ = P := (copyProjHermitian b _).eq
  have hD : Dᴴ = D := (tensorPowMatrix_isHermitian hρ n).eq
  rw [conjTranspose_mul, conjTranspose_mul, hP, hD, conjTranspose_mul, hP, hD,
    ← Matrix.mul_assoc, h] at h'
  exact h'.symm

/-- B58。每个标签下的细化事件权重等于压缩效应与单个表示块的迹配对。 -/
theorem labelEvent {ρ : CMatrix ι} (hρ : ρ.IsHermitian) (a : α)
    (E : CMatrix (TensorPower ι n)) :
    (labelProjection b a * E * labelProjection b a * tensorPowMatrix ρ n).trace =
      (blockEffect b a E * b.act a ρ).trace := by
  rw [refinedTrace _ _ _ (labelIdem b a) (labelCommutes b hρ a)]
  unfold labelProjection copyProjection blockEffect
  rw [Matrix.mul_sum, trace_sum, Matrix.sum_mul, trace_sum]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only
  rw [← Matrix.mul_assoc (E * tensorPowMatrix ρ n),
    trace_mul_cycle (E * tensorPowMatrix ρ n) (b.W a j) (b.W a j)ᴴ]
  simp only [Matrix.mul_assoc, b.intertwine]

theorem labelMarginal {ρ : CMatrix ι} (hρ : ρ.IsHermitian) (E : CMatrix (TensorPower ι n)) :
    (∑ a, (labelProjection b a * E * labelProjection b a * tensorPowMatrix ρ n).trace) =
      (E * tensorPowMatrix ρ n).trace := by
  simp_rw [fun a => labelEvent b hρ a E]
  exact blockBorn b ρ E

end
end TrimmedKeyl487
