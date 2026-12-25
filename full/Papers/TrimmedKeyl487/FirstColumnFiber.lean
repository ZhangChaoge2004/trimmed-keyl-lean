import Papers.TrimmedKeyl487.ShapeDecay
import Papers.TrimmedKeyl487.LongColumnEvent
import Papers.TrimmedKeyl487.HeightGeometric

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h K j : ℕ} {ρ : CMatrix (Fin d)}

theorem firstColumnFiber (hp : ρ.PosSemidef) (ht : ρ.trace = 1)
    (s : Finset (Diagram d n)) (hc : ∀ a ∈ s, columnHeight (rows a) = h) :
    ∑ a ∈ s, (physicalWeight a ρ).re ≤ (n.choose h : ℝ) / h.factorial := by
  let f : s → Diagram d (n-h) := fun a => deleteColumn a.val (hc a.val a.property)
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (deleteColumnInj (hc a.val a.property) (hc b.val b.property) he)
  have hn : ∑ b ∈ s.attach.image f, (physicalWeight b ρ).re ≤ 1 := by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun b _ _ => (Complex.nonneg_iff.mp (physicalWeightNonneg b hp)).1)).trans_eq
    rw [← Complex.re_sum,physicalNormalization _ ht,Complex.one_re]
  calc
    _ = ∑ a ∈ s.attach, (physicalWeight a.val ρ).re :=
      (Finset.sum_attach s (fun a => (physicalWeight a ρ).re)).symm
    _ ≤ ∑ a ∈ s.attach, ((n.choose h:ℝ) / h.factorial) * (physicalWeight (f a) ρ).re :=
      Finset.sum_le_sum fun a _ => stateColumnBound a.val (hc a.val a.property) hp ht
    _ = ((n.choose h:ℝ) / h.factorial) * ∑ b ∈ s.attach.image f, (physicalWeight b ρ).re := by
      rw [Finset.sum_image hi.injOn,Finset.mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hn

end
end TrimmedKeyl487
