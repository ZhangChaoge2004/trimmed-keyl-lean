import Papers.TrimmedKeyl487.HeadMaximum
import Papers.TrimmedKeyl487.PlaneRead

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {m f : ℕ} {X P : CMatrix (Fin m)}

def maximizesPlane (f : ℕ) (X P : CMatrix (Fin m)) :=
  isPlane f P ∧ ∀ Q, isPlane f Q → (Q * X).trace.re ≤ (P * X).trace.re

theorem planeMaximum (h : f < m) {v : Fin m → ℝ} (hv : Antitone v) (U : Rotation m) :
    maximizesPlane f (unitaryDiag U v) (randomProjector h.le U) := by
  refine ⟨randomPlane _ _,fun Q hq => ?_⟩
  have hh := planeChange hq U
  rw [ownRead,rotatedRead]
  exact headMax h hv (planeEntries hh) (planeSum hh)

theorem planeMaxUnique (h : f < m) {v : Fin m → ℝ} (hv : StrictAnti v) (U : Rotation m)
    (hp : maximizesPlane f (unitaryDiag U v) P) : P = randomProjector h.le U := by
  have he := le_antisymm ((planeMaximum h hv.antitone U).2 P hp.1)
    (hp.2 _ (randomPlane h.le U))
  rw [ownRead,rotatedRead] at he
  have hh := planeChange hp.1 U
  apply planeEqOfPair hp.1 (randomPlane h.le U)
  rw [randomProjectorDiag,rotatedRead]
  exact headTight h hv (planeEntries hh) (planeSum hh) he

theorem maximizerUnique (h : f < m) (hx : X.IsHermitian) (hs : powerDet X ≠ 0)
    {Q : CMatrix (Fin m)} (hp : maximizesPlane f X P) (hq : maximizesPlane f X Q) : P = Q := by
  obtain ⟨U,v,e,_,hv⟩ := orderedSpectrum hx
  rw [e] at hp hq
  exact (planeMaxUnique h (hv hs) U hp).trans (planeMaxUnique h (hv hs) U hq).symm

theorem kyFanFrame (h : f < m) (hx : X.IsHermitian) :
    ∃ (U : Rotation m) (v : Fin m → ℝ), X = unitaryDiag U v ∧ Antitone v ∧
      (randomProjector h.le U * X).trace.re = ∑ i : Fin f, v (Fin.castLE h.le i) ∧
      ∀ K : Matrix (Fin m) (Fin f) ℂ, Kᴴ * K = 1 →
        (K * Kᴴ * X).trace.re ≤ ∑ i : Fin f, v (Fin.castLE h.le i) := by
  obtain ⟨U,v,e,hv,_⟩ := orderedSpectrum hx
  have he : (randomProjector h.le U * X).trace.re = ∑ i : Fin f, v (Fin.castLE h.le i) := by
    rw [e,ownRead,← headScoreSum h.le]
    rfl
  refine ⟨U,v,e,hv,he,fun K hk => ?_⟩
  rw [← he,e]
  exact (planeMaximum h hv U).2 _ (isoPlane hk)

end
end TrimmedKeyl487
