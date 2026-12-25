import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open Metric Set MeasureTheory Module
open scoped NNReal ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem quarterPacking [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (s : Finset E) (hs : ∀ x ∈ s, ‖x‖ = 1)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1/4 < dist x y) :
    s.card ≤ 9 ^ finrank ℝ E := by
  let δ : ℝ := 1/8
  have hδ : 0 < δ := by norm_num [δ]
  have hd : (s : Set E).PairwiseDisjoint (fun x => ball x δ) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    exact (show δ + δ = 1/4 by norm_num [δ]).le.trans (hp x hx y hy hxy).le
  have hi : (⋃ x ∈ s, ball x δ) ⊆ ball (0 : E) (9*δ) := by
    refine iUnion₂_subset fun x hx => ball_subset_ball' ?_
    rw [dist_zero_right,hs x hx]
    norm_num [δ]
  have hv := measure_mono (μ := μ) hi
  rw [measure_biUnion_finset hd (fun _ _ => measurableSet_ball),
    μ.addHaar_ball_mul_of_pos _ (by norm_num : (0:ℝ) < 9) δ] at hv
  simp only [μ.addHaar_ball_center _ δ,Finset.sum_const,nsmul_eq_mul] at hv
  have h := (ENNReal.mul_le_mul_iff_left (measure_ball_pos μ (0:E) hδ).ne'
    measure_ball_lt_top.ne).mp hv
  have h' : (s.card:ℝ) ≤ (9:ℝ) ^ finrank ℝ E := by
    simpa using ENNReal.toReal_le_of_le_ofReal (by positivity) h
  exact_mod_cast h'

theorem quarterNet (m : ℕ) :
    ∃ s : Finset (EuclideanSpace ℂ (Fin m)), s.card ≤ 9 ^ (2*m) ∧
      (∀ x ∈ s, ‖x‖ = 1) ∧ ∀ x, ‖x‖ = 1 → ∃ y ∈ s, dist x y ≤ 1/4 := by
  let A := sphere (0 : EuclideanSpace ℂ (Fin m)) 1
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
  · have he' : finrank ℝ (EuclideanSpace ℂ (Fin m)) = 2*m := by
      rw [finrank_real_of_complex,finrank_euclideanSpace_fin]
    rw [← he']
    borelize (EuclideanSpace ℂ (Fin m))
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
