import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace TrimmedKeyl487
noncomputable section
variable {Y : Type} [MeasurableSpace Y] {N M : ℕ} {ε δ : ℝ}
variable (μ : Measure Y) [IsProbabilityMeasure μ] (X : Y → ℝ)

def centeredSample (z : Fin N → Y) : ℝ := ∑ j, (X (z j) - ∫ y, X y ∂μ)

theorem localMGF (hm : Measurable X) (hb : ∀ y, |X y| ≤ 1) (N : ℕ) :
    HasSubgaussianMGF (centeredSample (N:=N) μ X) N
      (Measure.pi (fun _ : Fin N => μ)) := by
  let C := fun y => X y - ∫ t, X t ∂μ
  have h : HasSubgaussianMGF C 1 μ := by
    have h0 := hasSubgaussianMGF_of_mem_Icc (a:=(-1:ℝ)) (b:=1) (μ:=μ)
      hm.aemeasurable (ae_of_all _ fun y => abs_le.mp (hb y))
    have h1 : ((‖(1:ℝ) - (-1)‖₊ / 2) ^ 2 : ℝ≥0) = 1 := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    rwa [h1] at h0
  have hC : Measurable C := hm.sub_const _
  have hi := iIndepFun_pi (μ:=fun _ : Fin N => μ) (X:=fun _ => C)
    (fun _ => hC.aemeasurable)
  have hg (i : Fin N) : HasSubgaussianMGF (fun z : Fin N → Y => C (z i)) 1
      (Measure.pi (fun _ : Fin N => μ)) := by
    have ht := measurePreserving_eval (fun _ : Fin N => μ) i
    refine HasSubgaussianMGF.of_map (X:=C) ht.measurable.aemeasurable ?_
    rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq]
    exact h
  have hh := HasSubgaussianMGF.sum_of_iIndepFun hi (s:=Finset.univ)
    (c:=fun _ => 1) (fun i _ => hg i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  exact hh

end
end TrimmedKeyl487
