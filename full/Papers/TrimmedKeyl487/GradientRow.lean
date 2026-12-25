import Papers.TrimmedKeyl487.GradientIdentity

open QIT Matrix
open scoped Matrix.Norms.L2Operator
namespace TrimmedKeyl487
noncomputable section

def flatTwo (n : ℕ) := fun _ : Fin n => (1 : Fin 3)

theorem flatTwoRows {n : ℕ} (hn : 0 < n) : rowCount (d:=2) (flatTwo n) = 1 := by
  have hle : rowCount (d:=2) (flatTwo n) ≤ 1 := rowCountBound _ (by intro; exact le_rfl)
  have hr : 0 < TKBounds.rowsOfColumns (d:=2) (flatTwo n) 0 :=
    Finset.card_pos.mpr ⟨⟨0,hn⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.zero_lt_one⟩⟩
  exact le_antisymm hle ((positiveRowIndex (d:=2) (flatTwo n) 0).mpr hr)

theorem flatTwoEnvelope {n : ℕ} (hn : 0 < n) (A : CMatrix (Fin 2)) (ha : A*A=1)
    (U : FlagUnitary 2) : gradientEnvelope (flatTwo n) A U = n+2 := by
  rw [gradientInvolution _ _ ha,flatTwoRows hn]
  simp [flatTwo]

end
end TrimmedKeyl487
