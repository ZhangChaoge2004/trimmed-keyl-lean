import Papers.TrimmedKeyl487.ExteriorPlaces

open QIT QIT.TensorPower Matrix
namespace TrimmedKeyl487
noncomputable section
variable {d n : ℕ}

theorem exteriorWeightLine (a : Diagram d n) (e : Slots (heights a) ≃ Fin n)
    {x : Word d n → ℂ} (hw : WeightVector (rows a) x) (ha : AlternatingColumns e x) :
    ∃! c : ℂ, x = c • wordFlag (heights a) e 1 := by
  obtain ⟨t⟩ := standardNonempty a
  let σ : Equiv.Perm (Fin n) := e.symm.trans (tableOrder t)
  have hs : e.trans σ = tableOrder t := by ext p; simp [σ]
  have h := placeAlternating ha σ
  rw [hs] at h
  have hl := alternatingLine t (placeWeight hw σ) h
  have hf : placeAction d σ *ᵥ wordFlag (heights a) e 1 = tableVector t := by
    rw [placeFlag,hs,tableVector]
  let c := (placeAction d σ *ᵥ x) t.val
  have he : x = c • wordFlag (heights a) e 1 := by
    have hh : placeAction d σ *ᵥ x = placeAction d σ *ᵥ (c • wordFlag (heights a) e 1) := by
      rw [mulVec_smul,hf]
      exact hl
    have hg := congrArg (fun v => (placeAction d σ)ᴴ *ᵥ v) hh
    simpa only [mulVec_mulVec,placeUnitary,one_mulVec] using hg
  refine ⟨c,he,?_⟩
  intro b hb
  exact (smul_left_injective ℂ (wordFlagNonzero (heights a) e)) (hb.symm.trans he)

end
end TrimmedKeyl487
