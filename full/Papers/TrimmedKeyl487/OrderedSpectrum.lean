import Papers.TrimmedKeyl487.GUESimple
import Mathlib.Data.Fin.Tuple.Sort

open QIT Matrix
namespace TrimmedKeyl487
noncomputable section
variable {m f : ℕ}

def sortCols (U : Rotation m) (σ : Equiv.Perm (Fin m)) : Rotation m := by
  let V := U.val.submatrix id σ
  have hv : Vᴴ * V = 1 := by
    apply Matrix.ext
    intro i j
    have h := congrArg (fun A : CMatrix (Fin m) => A (σ i) (σ j)) (rotationIso U)
    simpa only [V,Matrix.mul_apply,conjTranspose_apply,submatrix_apply,id_eq,Matrix.one_apply,
      σ.injective.eq_iff] using h
  exact ⟨V,hv,_root_.mul_eq_one_comm.mp hv⟩

def unitaryDiag (U : Rotation m) (v : Fin m → ℝ) : CMatrix (Fin m) :=
  U.val * (diagonal fun i => (v i : ℂ)) * U.valᴴ

theorem unitaryDiagPerm (U : Rotation m) (v : Fin m → ℝ) (σ : Equiv.Perm (Fin m)) :
    unitaryDiag (sortCols U σ) (v ∘ σ) = unitaryDiag U v := by
  apply Matrix.ext
  intro i j
  unfold unitaryDiag
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [mul_diagonal,conjTranspose_apply]
  exact Equiv.sum_comp σ (fun k => U.val i k * (v k : ℂ) * star (U.val j k))

theorem orderedSpectrum {X : CMatrix (Fin m)} (hx : X.IsHermitian) :
    ∃ (U : Rotation m) (v : Fin m → ℝ), X = unitaryDiag U v ∧ Antitone v ∧
      (powerDet X ≠ 0 → StrictAnti v) := by
  let w := fun i => OrderDual.toDual (hx.eigenvalues i)
  let σ := Tuple.sort w
  let v := hx.eigenvalues ∘ σ
  have hv : Antitone v := fun _ _ h => Tuple.monotone_sort w h
  refine ⟨sortCols hx.eigenvectorUnitary σ,v,?_,hv,?_⟩
  · rw [show v = hx.eigenvalues ∘ σ from rfl,unitaryDiagPerm]
    exact hx.spectral_theorem
  · intro hg i j hij
    apply lt_of_le_of_ne (hv hij.le)
    exact fun he => hij.ne' (σ.injective ((powerDetSimple hx).mp hg he))

def firstRows (f : ℕ) (i : Fin m) : ℝ := if i.val < f then 1 else 0

theorem firstRowsSum (h : f ≤ m) : ∑ i : Fin m, firstRows f i = f := by
  rw [show (∑ i : Fin m, firstRows f i) =
    ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < f), (1 : ℝ) by rw [Finset.sum_filter]; rfl]
  rw [Finset.sum_const,Fin.card_filter_val_lt,min_eq_right h,nsmul_eq_mul,mul_one]

theorem rowProjector (h : f ≤ m) :
    frame h * (frame h)ᴴ = diagonal (fun i : Fin m => (firstRows f i : ℂ)) := by
  apply Matrix.ext
  intro i j
  by_cases hi : i.val < f
  · let k : Fin f := ⟨i.val,hi⟩
    have hh : i = Fin.castLE h k := rfl
    rw [hh,Matrix.mul_apply]
    rw [Finset.sum_eq_single k]
    · by_cases hj : j = Fin.castLE h k
      · subst j
        simp [frame,firstRows,k,hi]
      · simp [frame,diagonal_apply_ne _ (Ne.symm hj),hj]
    · intro k' _ hk'
      simp [frame,Ne.symm hk']
    · simp
  · have hz (k : Fin f) : i ≠ Fin.castLE h k := fun he => hi (by rw [he]; exact k.isLt)
    rw [Matrix.mul_apply]
    by_cases hj : i = j
    · subst j
      simp [frame,hz,firstRows,hi]
    · simp [frame,hz,diagonal_apply_ne _ hj]

theorem randomProjectorDiag (h : f ≤ m) (U : Rotation m) :
    randomProjector h U = unitaryDiag U (firstRows f) := by
  rw [randomProjector,randomFrame,conjTranspose_mul,unitaryDiag,← rowProjector h]
  simp only [Matrix.mul_assoc]

end
end TrimmedKeyl487
