import Papers.TrimmedKeyl487.RegisterSizes
import Papers.TrimmedKeyl487.FixedTest

open QIT MeasureTheory ProbabilityTheory
namespace TrimmedKeyl487

variable {Y : Type} [MeasurableSpace Y] {d r n a : ℕ} {F ε δ : ℝ}

theorem smallInformation (M : GeneralPOVM Y (Word d n)) (hr : 1 ≤ r) (ha : 1 ≤ a)
    (hF : 1 ≤ F) (hdim : F ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hd : 0 < δ) (hu : δ ≤ 1/3)
    (hp : fixedSuccess M r a F ε ((1/65536)*δ))
    (hsmall : Real.log (2*a/δ) / ε^2 ≤ F * min (r:ℝ) F / 10^12) :
    let L := Real.log (2*a/δ)
    ∃ f R u : ℝ, F ≤ 4*f ∧ 0 < R ∧ 0 < u ∧ R ≤ u ∧ min (r:ℝ) u ≤ 2*R ∧
      u^3 = f*(L/ε^2) ∧
      L/128 ≤ (2*(256*ε)^2/f)*((n:ℝ)*R + n*((n:ℝ)-1)/R) := by
  let : NeZero a := ⟨by omega⟩
  obtain ⟨_,h,hf,h4,_,hc,_,hR,hrk,hk,hRu,hfl,_,_,_,ht⟩ :=
    registerSizes hr ha hF hdim he hs hd hu hsmall
  have hi := fixedTest M hR hk hrk h hf he hs hd hu ht hp
  refine ⟨_,_,_,h4,?_,?_,hRu,hfl,hc,hi⟩
  · exact_mod_cast (show 0 < _ from hR)
  · exact lt_of_lt_of_le (by exact_mod_cast (show 0 < _ from hR)) hRu

end TrimmedKeyl487
