import Papers.TrimmedKeyl487.DimensionCost

namespace TrimmedKeyl487
noncomputable section

theorem endpointRatio : 2 / Real.exp (136535/100000) ≤ 512/1000 := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 136535/100000) 7
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem strictRatio {r : ℝ} (hr : r ≤ 512/1000) :
    (Real.sqrt r + 1/10)^2 < 2/3 := by
  have hh : Real.sqrt r ≤ 716/1000 := by
    apply (Real.sqrt_le_iff.mpr ⟨by norm_num,?_⟩)
    linarith
  refine (pow_le_pow_left₀ (by positivity) (add_le_add_left hh (1/10)) 2).trans_lt ?_
  norm_num

theorem smallDimension {k H : ℕ} (hk : 94 ≤ k)
    (hH : (1/2:ℝ) * Real.exp (k/64) ≤ H) :
    (Real.sqrt (((k+trimCount k).choose (trimCount k):ℝ) / H) + 1/10)^2 < 2/3 :=
  strictRatio ((dimVsBook hk hH).trans endpointRatio)

end
end TrimmedKeyl487
