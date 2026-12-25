import Papers.TrimmedKeyl487.QuarterNet

open Metric Set MeasureTheory Module
open scoped NNReal ENNReal
namespace TrimmedKeyl487
noncomputable section

theorem realQuarterNet (m : ℕ) :
    ∃ s : Finset (EuclideanSpace ℝ (Fin m)), s.card ≤ 9 ^ m ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4 := by
  let A := sphere (0 : EuclideanSpace ℝ (Fin m)) 1
  let ε : ℝ≥0 := 1/8
  obtain ⟨C,_,hf,hc⟩ := exists_finite_isCover_of_isCompact (s := A)
    (show ε ≠ 0 by norm_num [ε]) (isCompact_sphere _ _)
  have h : packingNumber (2*ε) A ≠ ⊤ :=
    ((packingNumber_two_mul_le_externalCoveringNumber ε A).trans
      hc.externalCoveringNumber_le_encard).trans_lt hf.encard_lt_top |>.ne
  let N := maximalSeparatedSet (2*ε) A
  have hn : N.Finite := encard_ne_top_iff.mp ((encard_maximalSeparatedSet h).trans_ne h)
  have he : ((2*ε : ℝ≥0):ℝ) = 1/4 := by norm_num [ε]
  have hs (x) (hx : x ∈ hn.toFinset) : ‖x‖ = 1 := by
    have hx' : x ∈ A := maximalSeparatedSet_subset (hn.mem_toFinset.mp hx)
    simpa [A,mem_sphere] using hx'
  refine ⟨hn.toFinset,?_,hs,?_⟩
  · have he' : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := by rw [finrank_euclideanSpace_fin]
    conv_rhs => rw [← he']
    borelize (EuclideanSpace ℝ (Fin m))
    refine quarterPacking Measure.addHaar _ hs ?_
    intro x hx y hy hxy
    have hlt := isSeparated_maximalSeparatedSet (hn.mem_toFinset.mp hx)
      (hn.mem_toFinset.mp hy) hxy
    change (↑(2*ε) : ℝ≥0∞) < edist x y at hlt
    rw [edist_nndist,ENNReal.coe_lt_coe] at hlt
    rw [← he]
    exact hlt
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := isCover_maximalSeparatedSet h (show x ∈ A by simpa [A,mem_sphere])
    rw [← he]
    exact ⟨y,hn.mem_toFinset.mpr hy,edist_le_coe.mp hxy⟩

end
end TrimmedKeyl487
