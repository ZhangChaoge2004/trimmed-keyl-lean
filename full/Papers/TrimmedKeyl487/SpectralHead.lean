import Papers.TrimmedKeyl487.TopHaar

open QIT Matrix MeasureTheory Set
open scoped ComplexOrder
namespace TrimmedKeyl487
noncomputable section
attribute [local instance] rotationCompact
variable {m : ℕ}

def spectralHead (k : ℕ) (X : CMatrix (Fin m)) : ℝ :=
  if h : k < m then
    sSup ((fun U : Rotation m => (randomProjector h.le U * X).trace.re) '' univ)
  else X.trace.re

theorem spectralHeadContinuous (k : ℕ) :
    Continuous (spectralHead (m := m) k) := by
  change Continuous (fun X : CMatrix (Fin m) => spectralHead k X)
  by_cases h : k < m
  · let : NeZero m := ⟨(Nat.zero_lt_of_lt h).ne'⟩
    simp only [spectralHead,dite_eq_left h]
    apply IsCompact.continuous_sSup isCompact_univ
    exact Complex.continuous_re.comp (((outerContinuous h.le).comp continuous_snd).matrix_mul
      continuous_fst).matrix_trace
  · simp only [spectralHead,dite_eq_right h]
    exact Complex.continuous_re.comp continuous_id.matrix_trace

theorem diagSum (U : Rotation m) (v : Fin m → ℝ) :
    (unitaryDiag U v).trace.re = ∑ i, v i := by
  rw [unitaryDiag,trace_mul_cycle,rotationIso,Matrix.one_mul,trace_diagonal]
  simp

theorem spectralHeadDiag (k : ℕ) (U : Rotation m) {v : Fin m → ℝ} (hv : Antitone v) :
    spectralHead k (unitaryDiag U v) = headScore k v := by
  unfold spectralHead
  split
  next h =>
    have ha := (planeMaximum h hv U).2
    rw [← show (randomProjector h.le U * unitaryDiag U v).trace.re = headScore k v
      from ownRead h.le U v]
    apply IsGreatest.csSup_eq
    refine ⟨⟨U,mem_univ _,rfl⟩,?_⟩
    rintro _ ⟨V,_,rfl⟩
    exact ha _ (randomPlane h.le V)
  next h =>
    rw [diagSum,headScore]
    apply Finset.sum_congr rfl
    intro i _
    simp [firstRows,show i.val < k by omega]

def spectralEntry (X : CMatrix (Fin m)) (i : Fin m) :=
  spectralHead (i.val+1) X - spectralHead i.val X

theorem spectralEntryContinuous (i : Fin m) : Continuous (fun X => spectralEntry X i) :=
  (spectralHeadContinuous _).sub (spectralHeadContinuous _)

theorem spectralEntryDiag (U : Rotation m) {v : Fin m → ℝ} (hv : Antitone v) (i : Fin m) :
    spectralEntry (unitaryDiag U v) i = v i := by
  rw [spectralEntry,spectralHeadDiag _ _ hv,spectralHeadDiag _ _ hv,
    headScore,headScore,← Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · simp [firstRows]
  · intro j _ hj
    have hne : j.val ≠ i.val := fun h => hj (Fin.ext h)
    have he : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [firstRows,he]
  · simp

theorem diagPSD (U : Rotation m) {v : Fin m → ℝ} (hp : (unitaryDiag U v).PosSemidef)
    (i : Fin m) : 0 ≤ v i := by
  have h := hp.conjTranspose_mul_mul_same U.val
  unfold unitaryDiag at h
  simp only [← Matrix.mul_assoc,rotationIso,Matrix.one_mul] at h
  rw [Matrix.mul_assoc,rotationIso,Matrix.mul_one] at h
  have ht := (Complex.nonneg_iff.mp (h.diag_nonneg (i := i))).1
  simpa only [diagonal_apply_eq,Complex.ofReal_re] using ht

theorem diagPower (U : Rotation m) (v : Fin m → ℝ) (k : ℕ) :
    (unitaryDiag U v)^k = unitaryDiag U (fun i => v i ^ k) := by
  induction k with
  | zero =>
    have hu : U.val * U.valᴴ = 1 := U.property.2
    simp [unitaryDiag,hu]
  | succ k ih =>
    rw [pow_succ,ih]
    unfold unitaryDiag
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ U.valᴴ,
      rotationIso,Matrix.mul_one,Matrix.mul_assoc U.val (diagonal _),diagonal_mul_diagonal]
    simp only [pow_succ,Complex.ofReal_mul]

theorem spectralDecompose {X : CMatrix (Fin m)} (hx : X.PosSemidef) :
    (∀ i, 0 ≤ spectralEntry X i) ∧
      ∀ k : ℕ, (X^k).trace.re = ∑ i, spectralEntry X i ^ k := by
  obtain ⟨U,v,he,hv,_⟩ := orderedSpectrum hx.1
  rw [he] at hx ⊢
  simp only [spectralEntryDiag U hv,diagPower,diagSum]
  exact ⟨diagPSD U hx,fun _ => trivial⟩

end
end TrimmedKeyl487
