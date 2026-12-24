import Papers.TrimmedKeyl487.ColumnTrace
import Papers.TrimmedKeyl487.ColumnLoss
import Papers.TrimmedKeyl487.TallRatio
import Papers.TrimmedKeyl487.Accuracy

open QIT Matrix
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
variable {d n h N v K : ℕ} {ρ : CMatrix (Fin d)}

def lossSet (d n K v : ℕ) := Finset.univ.filter (fun a : Diagram d n => v ≤ loss a K)

def lossMass (ρ : CMatrix (Fin d)) (n K v : ℕ) :=
  ∑ a ∈ lossSet d n K v, (physicalWeight a ρ).re

theorem memLoss {a : Diagram d n} : a ∈ lossSet d n K v ↔ v ≤ loss a K := by
  simp [lossSet]

theorem lossMassNonneg (hp : ρ.PosSemidef) (n K v : ℕ) : 0 ≤ lossMass ρ n K v :=
  Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.mp (physicalWeightNonneg a hp)).1

theorem lossMassTotal (ht : ρ.trace = 1) (n K : ℕ) : lossMass ρ n K 0 = 1 := by
  simp only [lossMass,lossSet,Nat.zero_le,Finset.filter_true,← Complex.re_sum,
    physicalNormalization n ht,Complex.one_re]

theorem weightFiber (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hn : n ≤ N)
    (hv : 0 < v) (h : ℕ) :
    ∑ a ∈ lossSet d n (cutoff d N) v with columnHeight (rows a) = h, (physicalWeight a ρ).re ≤
      (1/16 : ℝ)^h * lossMass ρ (n-h) (cutoff d N) (v-h) := by
  let s := (lossSet d n (cutoff d N) v).filter (fun a => columnHeight (rows a) = h)
  have hc (a : s) : columnHeight (rows a.val) = h := (Finset.mem_filter.mp a.property).2
  let f : s → Diagram d (n-h) := fun a => deleteColumn a.val (hc a)
  have hi : Function.Injective f := by
    intro a b he
    exact Subtype.ext (deleteColumnInj (hc a) (hc b) he)
  have hl (a : s) : v ≤ loss a.val (cutoff d N) :=
    memLoss.mp (Finset.mem_filter.mp a.property).1
  have hk (a : s) : cutoff d N < h := by
    by_contra! hle
    have he := hl a
    rw [lossZero _ ((hc a).le.trans hle)] at he
    omega
  have hs : s.attach.image f ⊆ lossSet d (n-h) (cutoff d N) (v-h) := by
    intro b hb
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hb
    have he := hl a
    rw [lossDelete _ (hc a) (hk a)] at he
    apply memLoss.mpr
    exact Nat.sub_le_iff_le_add'.mpr he
  calc
    _ = ∑ a ∈ s.attach, (physicalWeight a.val ρ).re :=
      (Finset.sum_attach s (fun a => (physicalWeight a ρ).re)).symm
    _ ≤ ∑ a ∈ s.attach, (1/16 : ℝ)^h * (physicalWeight (f a) ρ).re := by
      refine Finset.sum_le_sum fun a _ => (stateColumnBound _ (hc a) hp ht).trans ?_
      exact mul_le_mul_of_nonneg_right
        (tallColumnRatio hn ((hc a) ▸ columnDimension (rows a.val)) (hk a))
        (Complex.nonneg_iff.mp (physicalWeightNonneg (f a) hp)).1
    _ = (1/16 : ℝ)^h * ∑ b ∈ s.attach.image f, (physicalWeight b ρ).re := by
      rw [Finset.sum_image hi.injOn,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg hs fun a _ _ =>
        (Complex.nonneg_iff.mp (physicalWeightNonneg a hp)).1) (by positivity)

theorem shapeDecay (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (hn : n ≤ N) (v : ℕ) :
    lossMass ρ n (cutoff d N) v ≤ (1/8 : ℝ)^v := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases hv : v = 0
    · rw [hv,lossMassTotal ht,pow_zero]
    have hs : ∀ a ∈ lossSet d n (cutoff d N) v, columnHeight (rows a) ∈ Finset.Ico 1 (n+1) := by
      intro a ha
      refine Finset.mem_Ico.mpr ⟨?_,Nat.lt_succ_of_le (columnLe a)⟩
      by_contra! hle
      have he := memLoss.mp ha
      rw [lossZero a (by omega)] at he
      omega
    calc
      _ = ∑ h ∈ Finset.Ico 1 (n+1), ∑ a ∈ lossSet d n (cutoff d N) v with
          columnHeight (rows a) = h, (physicalWeight a ρ).re :=
        (Finset.sum_fiberwise_of_maps_to (g := fun a => columnHeight (rows a)) hs
          (fun a => (physicalWeight a ρ).re)).symm
      _ ≤ ∑ h ∈ Finset.Ico 1 (n+1), (1/8 : ℝ)^v * (1/2 : ℝ)^h := by
        apply Finset.sum_le_sum
        intro h hh
        obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hh
        refine (weightFiber hp ht hn (Nat.pos_of_ne_zero hv) h).trans ?_
        exact (mul_le_mul_of_nonneg_left
          (ih (n-h) (by omega) (by omega) (v-h)) (by positivity)).trans (decayStep h v)
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_of_le_one_right (by positivity) (heightSum n)

theorem shapeTail (hp : ρ.PosSemidef) (ht : ρ.trace = 1) (n v : ℕ) :
    shapeSum ρ n v ≤ Real.exp (-Real.log 8 * v) := by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<8),← one_div]
  exact shapeDecay hp ht (le_refl n) v

end
end TrimmedKeyl487
