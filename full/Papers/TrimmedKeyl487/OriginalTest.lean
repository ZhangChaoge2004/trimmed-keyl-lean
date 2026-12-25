import Papers.TrimmedKeyl487.InformationTrial
import Papers.TrimmedKeyl487.PaddedKernel

open QIT MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace TrimmedKeyl487
noncomputable section

variable {d f n r a : ℕ} [NeZero a] [NeZero f] [NeZero (2*f)]
    {Y : Type} [MeasurableSpace Y] {δ ε : ℝ}

theorem originalTest (M : GeneralPOVM Y (Word d n)) (hr : 0 < r)
    (hk : 2*r ≤ f) (h : 2*f ≤ d) (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hd : 0 < δ) (hu : δ ≤ 1/3)
    (htail : 2*a*Real.exp (-(16:ℝ)^2 * (2*f:ℕ) * r * ε^2 / 2) ≤ (1/65536)*δ)
    (K : Kernel (Y × (Fin a → CMatrix (Fin (2*f)))) (Fin a → ℝ)) [IsMarkovKernel K]
    (hp : ∀ (q : Draw (2*f) f) (y : Fin a → CMatrix (Fin (2*f))), (∀ l, (y l).IsHermitian) →
      separatesAt ε ((1/65536)*δ) (K.sectL y ∘ₘ
        stateBorn M (zeroPadPositive h
          (plantedStateProperties (show r ≤ f by omega) (show f < 2*f by omega) hr q.1).1))
        (fun l => trialValue (show r ≤ f by omega) (show f < 2*f by omega) h q (y l))) :
    Real.log (2*a/δ)/128 ≤ 2 * (256*ε)^2 / f * ((n : ℝ)*r + n*((n : ℝ)-1)/r) := by
  have t : f < 2*f := by omega
  have k : r ≤ f := by omega
  let K' := K.comap (fun p : Record (2*f) n Y × (Fin a → CMatrix (Fin (2*f))) =>
    (p.1.2,p.2)) (by fun_prop)
  refine informationTrial (restrictPOVM h M) hr hk h he hs hd hu htail K' ?_
  intro q y hy
  unfold K'
  rw [paddedDecoder h M t k hr q.1 K y]
  exact hp q y hy

end
end TrimmedKeyl487
