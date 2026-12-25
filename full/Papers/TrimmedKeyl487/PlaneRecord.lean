import Papers.TrimmedKeyl487.DrawIntegral

open QIT QIT.TensorPower Matrix MeasureTheory Set
open scoped ComplexOrder Matrix.Norms.Operator ENNReal
namespace TrimmedKeyl487
noncomputable section
variable {d b n : ℕ} [NeZero d] [NeZero b] {P : CMatrix (Fin d)} {J : Matrix (Fin d) (Fin b) ℂ}

def planeFlagLaw (n b : ℕ) (P : CMatrix (Fin d)) : Measure (Rotation d) :=
  (rotations d).withDensity fun U => ENNReal.ofReal (planeDensity n b P U)

def planeRecordLaw (n b : ℕ) (P : CMatrix (Fin d)) : Measure (Outcome d n) :=
  (planeFlagLaw n b P).map (Prod.mk (rowLabel d n))

theorem planeRecordEvent (b : ℕ) (P : CMatrix (Fin d)) {S : Set (Outcome d n)}
    (hs : MeasurableSet S) :
    planeRecordLaw n b P S = ∫⁻ U in Prod.mk (rowLabel d n) ⁻¹' S,
      ENNReal.ofReal (planeDensity n b P U) ∂rotations d := by
  have hm := (measurableEmbedding_prodMk_left (β:=Rotation d) (rowLabel d n)).measurable
  rw [planeRecordLaw,Measure.map_apply hm hs,planeFlagLaw,withDensity_apply _ (hm hs)]

theorem drawnEvent (hn : 0 < n) (hj : Jᴴ * J = 1) {S : Set (Outcome d n)} (hs : MeasurableSet S)
    (W : Rotation b) :
    ENNReal.ofReal (((trimmedPOVM d n).effect S *
      ((planeKet hj W).tensorPower n).state.matrix).trace.re) =
      ∫⁻ U in Prod.mk (rowLabel d n) ⁻¹' S,
        ENNReal.ofReal (drawDensity n J W U) ∂rotations d := by
  rw [pureCopies,rowRecordEvent hn (planeKet hj W).state.pos
    (planeKet hj W).state_matrix_rank_le_one hs,planeKetState]
  rfl

end
end TrimmedKeyl487
