import Papers.TrimmedKeyl487.LogConfidence

namespace TrimmedKeyl487
variable {δ ε : ℝ} {N : ℕ}

theorem confidenceCopies (hd : 0 < δ) (hu : δ ≤ 1/3)
    (he : 0 < ε) (hs : ε ≤ 1/1024)
    (hp : (1-Real.sqrt (1-(1-8*ε^2)^(2*N)))/2 ≤ δ) :
    Real.log (1/(4*δ*(1-δ))) / (-2 * Real.log (1-8*ε^2)) ≤ N ∧
    Real.log (1/δ) / ε^2 ≤ 300*N := by
  have hδ : 0 < 1-δ := by linarith
  have hε : 0 < 1-8*ε^2 := by nlinarith [mul_self_le_mul_self he.le hs]
  have hbase : (1-8*ε^2)^(2*N) ≤ 4*δ*(1-δ) := by
    have hh : 1-2*δ ≤ Real.sqrt (1-(1-8*ε^2)^(2*N)) := by linarith
    have h2 := (Real.le_sqrt (show 0 ≤ 1-2*δ by linarith)
      (sub_nonneg.mpr (pow_le_one₀ hε.le (by nlinarith)))).mp hh
    nlinarith only [h2]
  have hlog := Real.log_le_log (pow_pos hε (2*N)) hbase
  rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
  have h1 : Real.log (1/(4*δ*(1-δ))) ≤ (N:ℝ) * (-2 * Real.log (1-8*ε^2)) := by
    rw [one_div,Real.log_inv]
    linarith only [hlog]
  obtain ⟨ho,hb⟩ := logOverlap he hs
  refine ⟨(div_le_iff₀ ho).mpr h1,?_⟩
  have hD : 0 < Real.log (1/δ) :=
    Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have hratio := (lt_div_iff₀ hD).mp (logNineEighths.1.trans_le (logConfidence hd hu))
  apply (div_le_iff₀ (sq_pos_of_pos he)).mpr
  linarith only [hratio,h1,mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N),hD]

end TrimmedKeyl487
