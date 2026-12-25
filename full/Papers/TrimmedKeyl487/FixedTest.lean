import Papers.TrimmedKeyl487.FixedDecoder

open QIT Matrix MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace TrimmedKeyl487
noncomputable section

variable {Y : Type} [MeasurableSpace Y] {d f n r R a : ℕ} {F ε δ : ℝ}

theorem fixedTest [NeZero a] (M : GeneralPOVM Y (Word d n)) (hR : 0 < R)
    (hk : 2*R ≤ f) (hr : R ≤ r) (h : 2*f ≤ d) (hf : ((2*f:ℕ) : ℝ) ≤ F)
    (he : 0 < ε) (hs : ε ≤ 1/1024) (hd : 0 < δ) (hu : δ ≤ 1/3)
    (htail : 2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * R * ε^2 / 2) ≤ (1/65536)*δ)
    (hp : fixedSuccess M r a F ε ((1/65536)*δ)) :
    Real.log (2*a/δ)/128 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*R + n*((n : ℝ)-1)/R) := by
  let : NeZero f := ⟨by omega⟩
  let : NeZero (2*f) := ⟨by omega⟩
  let : NeZero d := ⟨by omega⟩
  have k : R ≤ f := by omega
  have t : f < 2*f := by omega
  obtain ⟨K,hK,hg⟩ := fixedDecoder M h (by omega) hf he hp
  refine originalTest M hR hk h he hs hd hu htail K fun q y hy => ?_
  obtain ⟨hρ,ht,_⟩ := plantedStateProperties k t hR q.1
  exact hg _ (zeroPadPositive h hρ) ((zeroPadTrace h _).trans ht)
    (by rw [zeroPadRank,plantedStateRank k t hR]; exact hr) y hy

end
end TrimmedKeyl487
