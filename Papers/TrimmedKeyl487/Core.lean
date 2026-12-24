import Papers.TrimmedKeyl487.UnitFlag

open QIT Matrix
open scoped Kronecker
namespace TrimmedKeyl487
noncomputable section
variable {d k n : ℕ}

/-- 已测得形状中的实际切分。映射固定，且在所有环境矩阵上交织。 -/
theorem trimmedCartan (h : Fin k → Fin (d+1)) (hh : Antitone h)
    (hn : ∑ i, (h i).val = n) :
    let K := cutoff d n
    let s := shortCols h K
    let l := longCols h K
    let V := cartan h K
    (∀ i, rowAt s i = rowAt h i - rowAt h K ∧
      rowAt l i = min (rowAt h i) (rowAt h K)) ∧
    (∀ j, (s j).val ≤ K) ∧ (∀ j, K < (l j).val) ∧
    (∑ j, (s j).val) + discarded h K = n ∧
    discarded h K = (∑ i : Fin d, min (rowSize h i) (rowAt h K)) ∧
    Vᴴ * V = 1 ∧
    (∀ X : CMatrix (Fin d), (modelAction s X ⊗ₖ modelAction l X) * V = V * modelAction h X) ∧
    (∀ U : FlagUnitary d, V *ᵥ unitFlag h U = pairVector (unitFlag s U) (unitFlag l U)) ∧
    (∀ (ρ : CMatrix (Fin d)) (r m : ℕ), ρ.rank ≤ r →
      (m : ℂ) * (modelAction h ρ).trace ≠ 0 → rowCount s ≤ min K r) :=
  ⟨fun i => ⟨shortRow h hh _ i,longRow h hh _ i⟩,shortHeight h hh _,longHeight h hh _,
    (trimmedSize h hh _).symm.trans hn,discardedRows h hh _,cartanIso h _,
    cartanIntertwine h _,cartanUnitFlag h _,fun ρ _ m hr hp => modelShortRows h hh ρ hr m hp _⟩

/-- 在丢弃前先在两个压缩寄存器上给出完整的因子化关系。 -/
theorem trimmedCompression (h : Fin k → Fin (d+1)) (K : ℕ) (X : CMatrix (Fin d)) :
    (cartan h K)ᴴ * (modelAction (shortCols h K) X ⊗ₖ modelAction (longCols h K) X) *
      cartan h K = modelAction h X := by
  rw [Matrix.mul_assoc,cartanIntertwine,← Matrix.mul_assoc,cartanIso,Matrix.one_mul]

end
end TrimmedKeyl487
